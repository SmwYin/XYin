#!/usr/bin/env python3
"""Generate an offline dashboard. Reads Lean sources; never invokes or edits Lean."""
from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
import csv
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

from import_resolution import BRIDGE_DIRECTORY, BRIDGE_PREFIX, collect_import_resolution


SCHEMA_KEYS = {"schemaVersion", "categories", "projects", "approaches", "environments",
               "assignments", "overrides", "relations", "migrations"}
OPTIONAL_SCHEMA_KEYS = {"discoveredForMathlibDirectories", "targets", "structureVersion"}
ID_RE = re.compile(r"^[a-zA-Z0-9][a-zA-Z0-9_-]*$")
MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
IMPORT_COMPONENT = r"(?:«[^»\r\n]+»|[^\W\d][\w']*)"
IMPORT_MODULE_RE = re.compile(IMPORT_COMPONENT + r"(?:\." + IMPORT_COMPONENT + r")*")
IMPORT_DIRECTIVE_RE = re.compile(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?")
FORMATHLIB_IMPORT_RE = re.compile(
    r"^(?:(?:Mathlib|«Mathlib»)|(?:XYin|«XYin»)\.(?:ForMathlib|«ForMathlib»))(?:\.|$)")
ROLES = {"active", "alternative", "reference", "shared"}
GROUP_KINDS = {"approach", "implementation", "library", "support", "bridge"}
RELATIONS = {"alternative", "complementary", "mirror", "generalizes", "specializes",
             "equivalent_scope", "partial_integration", "unknown"}
STAGES = {"candidate", "preparing", "ready", "switching", "complete"}


class ConfigConflict(Exception):
    """The configuration changed after a scan or save began."""


def safe_directory_name(value: object) -> bool:
    return (isinstance(value, str) and 0 < len(value) <= 1000
            and not value.startswith(".")
            and not any(c in value for c in "/\\*?[]")
            and not any(ord(c) < 32 for c in value))


def safe_path(value: object, pattern: bool = False) -> bool:
    if not isinstance(value, str) or not value or len(value) > 1000:
        return False
    if "\\" in value or any(ord(c) < 32 for c in value):
        return False
    parts = value.split("/")
    if any(p in ("", ".", "..") for p in parts) or PurePosixPath(value).is_absolute():
        return False
    if not pattern and any(c in value for c in "*?[]"):
        return False
    return value in ("XYin.lean", "XYinTest.lean") or value.startswith(("XYin/", "XYinTest/"))


def is_formathlib_path(path: str) -> bool:
    return path == "XYin/ForMathlib.lean" or path.startswith("XYin/ForMathlib/")


def validate_config(config: object) -> list[str]:
    """Return validation errors. No inference, filesystem access, or mutation."""
    errors: list[str] = []
    if not isinstance(config, dict):
        return ["Configuration must be a JSON object"]
    if not SCHEMA_KEYS <= set(config) or not set(config) <= SCHEMA_KEYS | OPTIONAL_SCHEMA_KEYS:
        errors.append("Configuration has missing or unknown fields")
    if type(config.get("schemaVersion")) is not int or config["schemaVersion"] != 1:
        errors.append("schemaVersion must be 1")
    if "structureVersion" in config and (type(config["structureVersion"]) is not int or config["structureVersion"] != 2):
        errors.append("structureVersion must be 2 when provided")
    if "discoveredForMathlibDirectories" in config:
        directories = config["discoveredForMathlibDirectories"]
        if (not isinstance(directories, list) or len(directories) > 10000
                or any(not safe_directory_name(name) for name in directories)):
            errors.append("discoveredForMathlibDirectories must be an array of safe direct directory names")
        elif len(directories) != len(set(directories)):
            errors.append("discoveredForMathlibDirectories contains duplicate names")
    sets: dict[str, dict] = {}
    fields = {
        "categories": {"id", "label", "description"},
        "projects": {"id", "categoryId", "parentId", "label", "description"},
        "targets": {"id", "projectId", "label", "description"},
        "approaches": {"id", "projectId", "label", "description", "environmentId", "role", "entryModules"},
        "environments": {"id", "label", "toolchain", "note"},
        "assignments": {"id", "pattern", "projectId", "approachId"},
        "relations": {"id", "fromApproachId", "toApproachId", "kind", "note"},
        "migrations": {"id", "title", "sourcePaths", "targetPaths", "stage", "notes",
                       "consumerProjectIds", "adoptedProjectIds"},
    }
    for name, required in fields.items():
        values = config.get(name, [] if name == "targets" else None)
        sets[name] = {}
        if not isinstance(values, list) or len(values) > 10000:
            errors.append(f"{name} must be an array containing at most 10000 items")
            continue
        for i, row in enumerate(values):
            prefix = f"{name}[{i}]"
            if not isinstance(row, dict):
                errors.append(f"{prefix} must be an object")
                continue
            optional = {"kind", "targetId"} if name == "approaches" else set()
            if not required <= set(row) or not set(row) <= required | optional:
                errors.append(f"{prefix} has missing or unknown fields")
            ident = row.get("id")
            if not isinstance(ident, str) or not ID_RE.fullmatch(ident) or len(ident) > 100:
                errors.append(f"{prefix}.id is invalid")
            elif ident in sets[name]:
                errors.append(f"{prefix}.id is duplicated")
            else:
                sets[name][ident] = row
            for key in required & {"label", "description", "toolchain", "note", "title", "notes"}:
                value = row.get(key)
                if not isinstance(value, str) or len(value) > 10000 or (key in {"label", "title"} and not value.strip()):
                    errors.append(f"{prefix}.{key} must contain valid text")

    def ref(value, name, label, nullable=False):
        if nullable and value is None:
            return True
        valid = isinstance(value, str) and value in sets[name]
        if not valid:
            errors.append(f"{label} refers to an unknown entry in {name}")
        return valid

    def assignment(row, label):
        ref(row.get("projectId"), "projects", label)
        a = row.get("approachId")
        if ref(a, "approaches", label, nullable=True) and a is not None:
            if sets["approaches"][a].get("projectId") != row.get("projectId"):
                errors.append(f"{label}: the approach does not belong to the selected project")

    for ident, p in sets["projects"].items():
        ref(p.get("categoryId"), "categories", ident)
        parent = p.get("parentId")
        if ref(parent, "projects", ident, nullable=True) and parent is not None:
            if sets["projects"][parent].get("categoryId") != p.get("categoryId"):
                errors.append(f"{ident} and its parent project must belong to the same category")
        seen = {ident}
        while isinstance(parent, str) and parent in sets["projects"]:
            if parent in seen:
                errors.append(f"{ident} has a cycle in its project hierarchy")
                break
            seen.add(parent)
            parent = sets["projects"][parent].get("parentId")
    for ident, target in sets["targets"].items():
        ref(target.get("projectId"), "projects", ident)
    for ident, a in sets["approaches"].items():
        ref(a.get("projectId"), "projects", ident)
        ref(a.get("environmentId"), "environments", ident)
        if not isinstance(a.get("role"), str) or a["role"] not in ROLES:
            errors.append(f"{ident}.role is invalid")
        kind = a.get("kind", "implementation")
        if not isinstance(kind, str) or kind not in GROUP_KINDS:
            errors.append(f"{ident}.kind must identify an approach, implementation, library, support or bridge")
        if kind == "approach":
            target_id = a.get("targetId")
            if ref(target_id, "targets", ident):
                if sets["targets"][target_id].get("projectId") != a.get("projectId"):
                    errors.append(f"{ident}: its target must belong to the same project")
            if a.get("role") == "shared":
                errors.append(f"{ident}: an approach must have a current, alternative or reference role")
        elif a.get("targetId") is not None:
            errors.append(f"{ident}: only an explicit approach may select a target")
        modules = a.get("entryModules")
        if not isinstance(modules, list) or len(modules) > 1000 or any(not isinstance(m, str) or not MODULE_RE.fullmatch(m) for m in modules):
            errors.append(f"{ident}.entryModules must be an array of module names")
    for ident, a in sets["assignments"].items():
        assignment(a, ident)
        if not safe_path(a.get("pattern"), pattern=True):
            errors.append(f"{ident}.pattern must be a safe relative source path")
    overrides = config.get("overrides")
    if not isinstance(overrides, dict) or len(overrides) > 10000:
        errors.append("overrides must be an object")
    else:
        for path, row in overrides.items():
            if not safe_path(path) or not path.endswith(".lean"):
                errors.append("overrides contains an invalid Lean path")
            if not isinstance(row, dict) or set(row) != {"projectId", "approachId"}:
                errors.append(f"{path} has invalid assignment fields")
            else:
                assignment(row, path)
    for ident, r in sets["relations"].items():
        ref(r.get("fromApproachId"), "approaches", ident)
        ref(r.get("toApproachId"), "approaches", ident)
        if r.get("fromApproachId") == r.get("toApproachId"):
            errors.append(f"{ident} cannot link an approach to itself")
        if not isinstance(r.get("kind"), str) or r["kind"] not in RELATIONS:
            errors.append(f"{ident}.kind is invalid")
    for ident, m in sets["migrations"].items():
        if not isinstance(m.get("stage"), str) or m["stage"] not in STAGES:
            errors.append(f"{ident}.stage is invalid")
        for key in ("sourcePaths", "targetPaths"):
            values = m.get(key)
            if not isinstance(values, list) or len(values) > 2000 or any(not safe_path(p) for p in values):
                errors.append(f"{ident}.{key} must be an array of safe source paths")
            elif key == "targetPaths" and any(not is_formathlib_path(p) for p in values):
                errors.append(f"{ident} must target paths within XYin/ForMathlib/")
        for key in ("consumerProjectIds", "adoptedProjectIds"):
            values = m.get(key)
            if not isinstance(values, list) or len(values) > 10000 or any(not isinstance(x, str) for x in values):
                errors.append(f"{ident}.{key} must be an array of project IDs")
            else:
                if len(values) != len(set(values)):
                    errors.append(f"{ident}.{key} contains duplicate projects")
                for value in values:
                    ref(value, "projects", ident)
        consumers, adopted = m.get("consumerProjectIds"), m.get("adoptedProjectIds")
        if isinstance(consumers, list) and isinstance(adopted, list):
            if any(a not in consumers for a in adopted):
                errors.append(f"{ident}: adopted projects must be included among the planned consumers")
    return errors[:100]


def _available_id(name: str, used: set[str]) -> str:
    words = re.sub(r"([a-z0-9])([A-Z])", r"\1-\2", name)
    slug = re.sub(r"[^a-z0-9]+", "-", words.lower()).strip("-")[:60] or "topic"
    candidate = "fm-" + slug
    if candidate in used:
        candidate += "-" + hashlib.sha256(name.encode("utf-8")).hexdigest()[:8]
    base, suffix = candidate, 2
    while candidate in used:
        candidate = f"{base}-{suffix}"
        suffix += 1
    return candidate


def discover_formathlib_projects(config: dict, repo_root: Path | str) -> tuple[dict, dict]:
    """Add defaults once per direct directory, retaining every existing row verbatim."""
    result = deepcopy(config)
    summary = {"projectsAdded": [], "rulesAdded": [], "directories": [], "warnings": []}
    directory = Path(repo_root) / "XYin" / "ForMathlib"
    if not directory.is_dir() or directory.is_symlink():
        return result, summary
    children = sorted((p for p in directory.iterdir()
                       if not p.name.startswith(".") and p.is_dir() and not p.is_symlink()),
                      key=lambda p: p.name)
    if not any(row["id"] == "formathlib" for row in result["categories"]):
        if children:
            summary["warnings"].append("ForMathlib discovery was skipped because the formathlib category is absent. Existing categories were left unchanged.")
        return result, summary
    considered = set(result.get("discoveredForMathlibDirectories", []))
    project_ids = {p["id"] for p in result["projects"]}
    rule_ids = {r["id"] for r in result["assignments"]}
    defaults = []
    for child in children:
        name = child.name
        if not safe_directory_name(name):
            summary["warnings"].append(f"Skipped ForMathlib directory {name!r}: its name cannot be represented safely by an assignment pattern.")
            continue
        if name in considered:
            continue
        prefix = f"XYin/ForMathlib/{name}/"
        canonical_patterns = {prefix + "**/*.lean", prefix + "**"}
        if any(rule["pattern"] in canonical_patterns for rule in result["assignments"]):
            considered.add(name)
            summary["directories"].append(name)
            continue
        matches = [p for p in result["projects"] if p["categoryId"] == "formathlib"
                   and p["parentId"] is None and p["label"] == name]
        if len(matches) > 1:
            summary["warnings"].append(f"Skipped ForMathlib directory {name!r}: more than one top-level project has that label. Choose its project manually before refreshing again.")
            continue
        if matches:
            project = matches[0]
        else:
            ident = _available_id(name, project_ids)
            project = {"id": ident, "categoryId": "formathlib", "parentId": None,
                       "label": name,
                       "description": f"Shared {name} modules discovered in XYin/ForMathlib/{name}. Classification is configurable; source files remain in place."}
            result["projects"].append(project)
            project_ids.add(ident)
            summary["projectsAdded"].append(ident)
        ident = _available_id(name, rule_ids)
        rule_ids.add(ident)
        defaults.append({"id": ident, "pattern": prefix + "**/*.lean",
                         "projectId": project["id"], "approachId": None})
        summary["rulesAdded"].append(ident)
        considered.add(name)
        summary["directories"].append(name)
    if defaults:
        recognised_fallbacks = {
            "fallback-xyin": "XYin/**/*.lean", "fallback-tests": "XYinTest/**/*.lean",
            "entry-xyin": "XYin.lean", "entry-tests": "XYinTest.lean",
        }
        insertion = 0
        for rule in result["assignments"]:
            if (recognised_fallbacks.get(rule["id"]) != rule["pattern"]
                    or rule["projectId"] != "others-support" or rule["approachId"] is not None):
                break
            insertion += 1
        result["assignments"][insertion:insertion] = defaults
    if summary["directories"]:
        result["discoveredForMathlibDirectories"] = (
            result.get("discoveredForMathlibDirectories", []) + summary["directories"])
    return result, summary


def _without_comments_and_strings(text: str) -> str:
    """Preserve newlines while blanking nested Lean comments and quoted strings."""
    result, i, depth, string, escaped_name = [], 0, 0, False, False
    while i < len(text):
        c, pair = text[i], text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                result.extend("  ")
                i += 2
                continue
            if pair == "-/":
                depth -= 1
                result.extend("  ")
                i += 2
                continue
            result.append("\n" if c == "\n" else " ")
        elif escaped_name:
            result.append(c)
            if c == '»':
                escaped_name = False
        elif string:
            if c == "\\" and i + 1 < len(text):
                result.extend("\n" if x == "\n" else " " for x in text[i:i + 2])
                i += 2
                continue
            if c == '"':
                string = False
            result.append("\n" if c == "\n" else " ")
        elif c == '«':
            escaped_name = True
            result.append(c)
        elif pair == "/-":
            depth = 1
            result.extend("  ")
            i += 2
            continue
        elif pair == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            result.append(" " * (end - i))
            i = end
            continue
        elif c == '"':
            string = True
            result.append(" ")
        else:
            result.append(c)
        i += 1
    return "".join(result)


def parse_import_entries(text: str) -> list[dict]:
    """Read explicit header imports, retaining the module token's source line.

    Lean's header allows public/meta imports and import all, with whitespace
    across lines. Keep the older scanner's leniency for names on the same line.
    Stop at the first non-header command so quoted command syntax is not read
    as an actual dependency.
    """
    source = _without_comments_and_strings(text)
    prefix = re.match(r"\s*(?:module\b\s*)?(?:prelude\b\s*)?", source)
    position = prefix.end()
    entries = []
    while directive := IMPORT_DIRECTIVE_RE.match(source, position):
        position = directive.end()
        while module := IMPORT_MODULE_RE.match(source, position):
            raw = module[0]
            if raw in {"public", "meta", "import", "all", "def", "theorem", "namespace", "section"}:
                break
            entries.append({"module": raw, "line": source.count("\n", 0, module.start()) + 1})
            position = module.end()
            spacing = re.match(r"[ \t]+", source[position:])
            if not spacing:
                break
            position += spacing.end()
        # A keyword at the current position is either the next import directive
        # or the first body command; the outer match makes that distinction.
    return entries


def parse_imports(text: str) -> list[str]:
    return list(dict.fromkeys(re.sub(r"«([^»]*)»", r"\1", item["module"])
                              for item in parse_import_entries(text)))


def _git(root: Path, *args: str) -> str:
    try:
        result = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,
                                timeout=10, env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"})
        return result.stdout.strip() if result.returncode == 0 else ""
    except (OSError, subprocess.TimeoutExpired):
        return ""


def _load_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def _cox_ticket_scope(tickets: list[dict], files: dict) -> list[str]:
    """Map the original flat Cox board to the files still present in this checkout."""
    prefix = "XYin/PhD/Cox/Theorem11_1/"
    # Most moves just introduced directory separators in a ClassField or Chebotarev name.
    renames = {
        "ClassField/Completion/DVR": "ClassFieldCompleteDVR",
        "ClassField/Construction/AuxiliaryFamily": "ClassFieldConstruction",
        "ClassField/Construction/NormRay": "ClassFieldConstruction",
        "ClassField/Descent/SemilinearTransport": "ClassFieldDescent",
        "ClassField/Series/Convergence": "ClassFieldConvergentSeries",
        "ClassField/Herbrand/Diagonal": "ClassFieldDiagonalHerbrand",
        "ClassField/Radical/FiniteGenerators": "ClassFieldFiniteRadicalGenerators",
        "ClassField/Radical/FiniteUnramified": "ClassFieldFiniteRadicalUnramified",
        "ClassField/Herbrand/InfinitePlace": "ClassFieldInfinitePlaceHerbrand",
        "ClassField/Series/LogExp": "ClassFieldLogExp",
        "ClassField/Series/PowerSeries": "ClassFieldPowerSeries",
        "Chebotarev/Artin/AnalyticContinuation": "ChebotarevArtin",
        "Chebotarev/Artin/Characters": "ChebotarevArtin",
        "Chebotarev/Artin/Factorization": "ChebotarevArtin",
        "Orders/Basic": "Orders",
        "Orders/Conductor": "Orders",
        "Orders/Extension": "Orders",
        "Orders/IdealJ": "Orders",
        "Orders/Lattice": "Orders",
        "Orders/Norm": "Orders",
        "Orders/PrimitiveIdeal": "Orders",
        "Orders/Proper": "Orders",
        "Orders/Quadratic": "Orders",
        "Orders/Arithmetic": "OrderArithmetic",
        "Orders/Classes": "OrderClasses",
        "Orders/Coprimality": "OrderCoprimality",
        "Orders/Forms": "OrderForms",
        "RingClassField/Conjugation": "RingClassConjugation",
        "RingClassField/Splitting": "RingClassSplitting",
    }
    paths = {t.get("file") for t in tickets}
    scope = paths.intersection(files)
    missing = paths.difference(files)
    for path in files:
        if not path.startswith(prefix):
            continue
        stem = path.removeprefix(prefix).removesuffix(".lean")
        old = renames.get(stem)
        if not old and stem.startswith(("ClassField/", "Chebotarev/")):
            old = stem.replace("/", "")
        if old and prefix + old + ".lean" in missing:
            scope.add(path)
    return sorted(scope)


def _historical_records(root: Path, files: dict) -> tuple[list, list, list]:
    evidence, boards, warnings = [], [], []
    review_rel = "progress/forMathlib-review.tsv"
    review = root / review_rel
    if review.is_file():
        try:
            with review.open(encoding="utf-8-sig", newline="") as stream:
                rows = list(csv.DictReader(stream, delimiter="\t", strict=True))
            current = [r for r in rows if r["当前文件"]]
            assessed = sum(bool(r["原评估"]) and r["原评估"] != "未独立评估" for r in rows)
            counts = {"Current declarations": len(current),
                      "Retired names": len(rows) - len(current),
                      "Original assessments": assessed}
            followups = [r for r in rows if r.get("补评进度") == "已独立评估" and r.get("补评结论")]
            if followups:
                counts["Follow-up assessments"] = len(followups)
                counts["Retired after follow-up"] = sum(not r["当前文件"] for r in followups)
                for action, label in (("保留", "Kept"), ("推广", "Generalised"), ("复用", "Reused")):
                    counts[f"{label} after follow-up"] = sum(
                        r.get("处理状态") == action for r in followups if r["当前文件"]
                    )
            boards.append({"id": "formathlib-review", "label": "ForMathlib · stages 1–5",
                           "sourcePath": review_rel, "counts": counts})
        except (OSError, UnicodeError, csv.Error, KeyError) as exc:
            warnings.append(f"Could not read {review_rel} ({exc})")
    overview = root / "PROJECT_OVERVIEW.md"
    if overview.is_file():
        content = overview.read_text(encoding="utf-8")
        date_match = re.search(r"Generated:\s*([\d-]+)", content)
        # Freeze the inventory named by this historical report. New migrations into
        # these directories must never inherit an older report's claimed coverage.
        nt = "XYin/ForMathlib/NumberTheory/"
        scope = []
        if date_match and date_match[1] == "2026-11-04":
            scope = ([nt + "ModularForms/QExpansion/" + name + ".lean" for name in
                      ("Basic", "CuspRepresentatives", "ChangeRepresentative", "Algebra", "ModularForm", "Order", "Degenerate")]
                     + [nt + "ModularFunctions/LaurentQExpansion/" + name + ".lean" for name in
                        ("Basic", "Algebra", "Convergence")]
                     + [nt + "ModularFunctions/JFunction/" + name + ".lean" for name in
                        ("Basic", "QExpansion", "Properties", "Lattice", "EllipticCurve")]
                     + [nt + "ModularForms/Discriminant/QExpansion.lean",
                        nt + "ModularForms/EisensteinSeries/QExpansion.lean",
                        "XYin/ForMathlib/RingTheory/PowerSeries/HasCoeffsIn.lean"])
        evidence.append({"id": "formathlib-overview", "label": "ForMathlib NT / RT historical review",
                         "kind": "historical", "date": date_match[1] if date_match else "",
                         "environmentId": "xyin", "status": "historical-report",
                         "scope": scope, "sourcePath": "PROJECT_OVERVIEW.md",
                         "summary": "The historical overview covers NumberTheory / RingTheory, not the entire repository. This scan indexes the report without running a build."})
    board_rel = ".mathlib-quality/cox11-1/board"
    board = root / board_rel
    if (board / "tickets.json").is_file():
        try:
            tickets = _load_json(board / "tickets.json")
            statuses, dates = {}, []
            for path in sorted((board / "files").glob("*.md")) + [board / "tickets.md"]:
                current = None
                for line in path.read_text(encoding="utf-8").splitlines():
                    match = re.match(r"### \[(C11-[A-Z0-9-]+)\]", line)
                    if match:
                        current = match[1]
                    elif current and (match := re.match(r"- \*\*Status\*\*: *(\w+)(.*)", line)):
                        statuses[current] = match[1]
                        if date := re.search(r"\d{4}-\d{2}-\d{2}", match[2]):
                            dates.append(date[0])
                        current = None
            counts = dict(Counter(statuses.get(t["id"], "unknown") for t in tickets))
            boards.append({"id": "cox11", "label": "Cox 11.1 task records", "counts": counts,
                           "sourcePath": board_rel + "/tickets.json"})
            evidence.append({"id": "cox11-board", "label": "Cox 11.1 historical ticket records",
                             "kind": "historical", "date": max(dates, default=""),
                             "environmentId": "xyin", "status": "historical-record",
                             "scope": _cox_ticket_scope(tickets, files),
                             "sourcePath": board_rel + "/files/Main.md",
                             "summary": "Counts are recalculated from each ticket's Status field, including proof and cleanup tasks. They do not represent a fresh verification of the current source."})
            warnings.append("The Cox board header contains an old summary. This dashboard recalculates individual ticket statuses; task completion is separate from current build evidence.")
        except (OSError, ValueError, KeyError, TypeError) as exc:
            warnings.append(f"Could not read Cox task records: {exc}")
    else:
        warnings.append("Local .mathlib-quality/Cox task records are unavailable. That directory is not tracked by Git; other dashboard data remains available.")
    receipt_rel = BRIDGE_DIRECTORY + "AINTLIBBridgeReceipt.json"
    receipt_file = root / receipt_rel
    if receipt_file.is_file():
        try:
            receipt = _load_json(receipt_file)
            scope, matched, changed, missing = [], 0, [], []
            hashes = receipt.get("source_sha256", {})
            for name, expected in hashes.items():
                path = BRIDGE_PREFIX + name
                scope.append(path)
                actual = files.get(path)
                if not actual:
                    missing.append(path)
                elif actual["sha256"] == expected:
                    matched += 1
                else:
                    changed.append(path)
            evidence.append({"id": "aintlib-checkpoint", "label": "AINTLIB cumulative checkpoint",
                             "kind": "historical", "date": receipt.get("verified_at_utc", ""),
                             "environmentId": "aintlib", "status": "source-drift" if changed or missing else "historical-source-match",
                             "scope": scope, "sourcePath": receipt_rel,
                             "summary": (f"The recorded build exited with code {receipt.get('build_exit_code', 'unknown')}. "
                                         f"{matched} of {len(hashes)} source files match the receipt, "
                                         f"{len(changed)} changed and {len(missing)} are missing. "
                                         "The dashboard compares hashes without running the pinned build."),
                             "toolchain": receipt.get("toolchain", ""),
                             "sourceMatch": {"matched": matched, "total": len(hashes), "changed": changed, "missing": missing}})
            if changed or missing:
                warnings.append("Source covered by the historical AINTLIB checkpoint has changed or is missing. See the verification records for details.")
        except (OSError, ValueError, TypeError) as exc:
            warnings.append(f"Could not read AINTLIB historical records: {exc}")
    return evidence, boards, warnings


def collect_snapshot(repo_root: Path | str) -> dict:
    root = Path(repo_root).resolve()
    candidates = [root / "XYin.lean", root / "XYinTest.lean"]
    for directory in (root / "XYin", root / "XYinTest"):
        if directory.is_dir() and not directory.is_symlink():
            candidates.extend(directory.rglob("*.lean"))
    files = []
    import_check = {"checkedFiles": 0, "violations": []}
    for path in sorted(set(candidates)):
        if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(root):
            continue
        rel = path.relative_to(root).as_posix()
        raw = path.read_bytes()
        text = raw.decode("utf-8", errors="replace")
        entries = parse_import_entries(text)
        if is_formathlib_path(rel):
            import_check["checkedFiles"] += 1
            import_check["violations"].extend(
                {"path": rel, **item} for item in entries
                if not FORMATHLIB_IMPORT_RE.match(item["module"]))
        files.append({"path": rel, "module": rel[:-5].replace("/", "."),
                      "imports": list(dict.fromkeys(re.sub(r"«([^»]*)»", r"\1", item["module"])
                                                    for item in entries)),
                      "importEntries": entries,
                      "lines": len(text.splitlines()),
                      "sha256": hashlib.sha256(raw).hexdigest()})
    evidence, boards, warnings = _historical_records(root, {f["path"]: f for f in files})
    toolchain_file = root / "lean-toolchain"
    toolchain = toolchain_file.read_text(encoding="utf-8").strip() if toolchain_file.exists() else ""
    return {"schemaVersion": 1, "generatedAt": datetime.now(timezone.utc).isoformat(),
            "repoRoot": str(root), "git": {"branch": _git(root, "branch", "--show-current"),
            "head": _git(root, "rev-parse", "HEAD"),
            "dirty": bool(_git(root, "status", "--porcelain", "--untracked-files=normal"))},
            "toolchain": toolchain,
            "files": files, "evidence": evidence, "boards": boards, "warnings": warnings,
            "forMathlibImportCheck": import_check,
            "importResolution": collect_import_resolution(root, files, toolchain)}


def _atomic_write(path: Path, content: str | bytes) -> None:
    data = content.encode("utf-8") if isinstance(content, str) else content
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".dashboard-", delete=False) as temp:
        temporary = Path(temp.name)
        try:
            temp.write(data)
            temp.flush()
            os.fsync(temp.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def _json_for_script(value: object) -> str:
    return json.dumps(value, ensure_ascii=False).replace("<", "\\u003c").replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")


def render_html(progress: Path, state: dict) -> str:
    web = progress / "web"
    template = (web / "template.html").read_text(encoding="utf-8")
    replacements = {
        "<!--STYLE-->": "<style>\n" + "\n".join((web / name).read_text(encoding="utf-8") for name in ("style.css", "map.css")) + "\n</style>",
        "<!--MODEL-->": "<script>\n" + (web / "model.js").read_text(encoding="utf-8") + "\n</script>",
        "<!--MAP-->": "<script>\n" + "\n".join((web / name).read_text(encoding="utf-8") for name in ("map-model.js", "fog-assets.js", "map.js")) + "\n</script>",
        "<!--APP-->": "<script>\n" + (web / "app.js").read_text(encoding="utf-8") + "\n</script>",
        "<!--DATA-->": "<script>window.XYIN_DATA = " + _json_for_script(state) + ";</script>",
    }
    for placeholder, replacement in replacements.items():
        if placeholder not in template:
            raise ValueError(f"HTML template is missing {placeholder}")
        template = template.replace(placeholder, replacement)
    return template


def generate(repo_root: Path | str, *, discover: bool = True) -> dict:
    root = Path(repo_root).resolve()
    progress = root / "progress"
    raw = (progress / "config.json").read_bytes()
    config = json.loads(raw)
    errors = validate_config(config)
    if errors:
        raise ValueError("Invalid configuration: " + "; ".join(errors))
    original = config
    summary = {"projectsAdded": [], "rulesAdded": [], "directories": [], "warnings": []}
    if discover:
        config, summary = discover_formathlib_projects(config, root)
        errors = validate_config(config)
        if errors:
            raise ValueError("Invalid discovered configuration: " + "; ".join(errors))
    updated_raw = ((json.dumps(config, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
                   if config != original else raw)
    snapshot = collect_snapshot(root)
    snapshot["warnings"].extend(summary["warnings"])
    state = {"config": config, "snapshot": snapshot,
             "revision": hashlib.sha256(updated_raw).hexdigest(), "discovery": summary}
    html = render_html(progress, state)
    if (progress / "config.json").read_bytes() != raw:
        raise ConfigConflict("The configuration changed while the scan was running. Your saved configuration was left unchanged; refresh to load the latest version.")
    if updated_raw != raw:
        _atomic_write(progress / "config.json", updated_raw)
    _atomic_write(progress / "snapshot.json", json.dumps(state["snapshot"], ensure_ascii=False, indent=2) + "\n")
    _atomic_write(progress / "index.html", html)
    return state


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args()
    state = generate(args.repo)
    print(f"Generated {args.repo.resolve() / 'progress/index.html'} ({len(state['snapshot']['files'])} Lean files; no build run)")
