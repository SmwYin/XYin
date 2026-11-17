#!/usr/bin/env python3
"""Preview or apply the one-time dashboard structure migration; never edit Lean."""
from __future__ import annotations

import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path

from generate import ConfigConflict, _atomic_write, validate_config


# Existing project and group descriptions are deliberately not replaced by these
# descriptions. These are used only for newly created topic projects and targets.
TOPICS = {
    "fm-number-theory-qexp": ("fm-number-theory", "q-expansion", "Shared q-expansion modules and their adoption by research projects."),
    "fm-number-theory-laurent": ("fm-number-theory", "Laurent q-expansion", "Shared Laurent q-expansion modules and their interfaces."),
    "fm-number-theory-j": ("fm-number-theory", "j-function", "The j-function and its supporting Delta and Eisenstein q-expansions."),
    "fm-linear-algebra-hnf": ("fm-linear-algebra", "Hermite normal form", "The shared implementation for general finite integer matrices."),
    "fm-ring-theory-coeffs": ("fm-ring-theory", "Coefficient rings", "Power series with coefficients in a specified ring."),
    "foundation-modular-api": ("foundation-modular", "Bundled modular-function API", "Alternative interfaces for the same bundled modular-function target, using the existing manifold and cusp predicates."),
    "foundation-modular-meromorphy": ("foundation-modular", "One-dimensional scalar meromorphy", "Comparison of preferred charts and local analytic fractions on scalar-valued one-dimensional complex manifolds. The local-fraction implementation also has a broader model scope."),
    "foundation-modular-uhp": ("foundation-modular", "Upper half-plane interface", "The specialised upper half-plane meromorphy predicate and its checks."),
    "foundation-modular-sheaf": ("foundation-modular", "Meromorphic sheaf construction", "The reference sheaf construction and its section-field interfaces. Comparisons with analytic representatives are recorded separately."),
    "foundation-modular-bridges": ("foundation-modular", "Comparisons and integration", "Shared comparison, integration and geometry experiments. Aggregate entry modules can import several topics."),
    "foundation-hnf-rank-two": ("foundation-hnf", "Rank-two applications", "Rank-two existence and uniqueness, lattice applications and their supporting rectangular-matrix API."),
    "foundation-hnf-general": ("foundation-hnf", "General integer matrices", "Existence and uniqueness of HNF for general finite integer matrices; a broader scope than the rank-two application."),
    "cox-11-1-integrality": ("cox-11-1", "Part (i): integrality", "Alternative proofs of integrality of ideal j-values. Main is an aggregate entry module containing both parts of Theorem 11.1."),
    "cox-11-1-class-field": ("cox-11-1", "Class field theory", "The independent class field construction and Chebotarev prerequisites used by Part (ii); these are not alternatives to the integrality proofs."),
    "modular-curve-plane": ("modular-curve", "Plane model and function field", "The modular-polynomial plane model and analytic modular function field. This complements the actual modular curve and needs a normalisation comparison."),
    "modular-curve-aintlib": ("modular-curve", "Actual modular curve in AINTLIB", "The actual coarse modular curve in its separate pinned AINTLIB environment; complementary to the plane model."),
}

# group ID: expected original owner, destination topic (or None), semantic kind,
# target key (or None). A manually typed or relocated group is not inferred again.
GROUPS = {
    "fm-qexp": ("fm-number-theory", "fm-number-theory-qexp", "library", None),
    "fm-laurent": ("fm-number-theory", "fm-number-theory-laurent", "library", None),
    "fm-j": ("fm-number-theory", "fm-number-theory-j", "library", None),
    "fm-hnf": ("fm-linear-algebra", "fm-linear-algebra-hnf", "library", None),
    "fm-coeffs": ("fm-ring-theory", "fm-ring-theory-coeffs", "library", None),
    "phd-qexp": ("foundation-qexp", None, "implementation", None),
    "phd-laurent": ("foundation-laurent", None, "implementation", None),
    "mf-production": ("foundation-modular", "foundation-modular-api", "approach", "modular-function-api"),
    "mf-prototype": ("foundation-modular", "foundation-modular-api", "approach", "modular-function-api"),
    "mmero-uhp": ("foundation-modular", "foundation-modular-uhp", "implementation", None),
    "mmero-charts": ("foundation-modular", "foundation-modular-meromorphy", "approach", "scalar-one-dimensional-meromorphy"),
    "mmero-fraction": ("foundation-modular", "foundation-modular-meromorphy", "approach", "scalar-one-dimensional-meromorphy"),
    "mmero-sheaf": ("foundation-modular", "foundation-modular-sheaf", "library", None),
    "mmero-common": ("foundation-modular", "foundation-modular-bridges", "bridge", None),
    "phd-integral": ("foundation-integral", None, "implementation", None),
    "phd-j": ("foundation-j", None, "implementation", None),
    "hnf-rank-two": ("foundation-hnf", "foundation-hnf-rank-two", "implementation", None),
    "hnf-general": ("foundation-hnf", "foundation-hnf-general", "implementation", None),
    "cox-core": ("cox-11bc", None, "implementation", None),
    "cox-main": ("cox-11-1", "cox-11-1-integrality", "approach", "cox-theorem-11-1-i"),
    "cox-book": ("cox-11-1", "cox-11-1-integrality", "approach", "cox-theorem-11-1-i"),
    "curve-local": ("modular-curve", "modular-curve-plane", "implementation", None),
    "curve-aintlib": ("modular-curve", "modular-curve-aintlib", "implementation", None),
}

TARGETS = {
    "modular-function-api": ("Bundled modular-function API", "Implement the bundled modular-function interface with the same manifold meromorphy and cusp-growth conditions; compare the production bundle and the bundled-class experiment. Recorded aggregate entry modules may also include supporting work outside this target."),
    "scalar-one-dimensional-meromorphy": ("Scalar meromorphy on one-dimensional complex manifolds", "Compare preferred charts and local analytic fractions for scalar-valued functions on one-dimensional analytic complex manifolds. Their additional vector-valued or higher-dimensional APIs are outside this shared target; the recorded equivalence retains its stated hypotheses. Recorded aggregate entry modules may also include supporting work outside this target."),
    "cox-theorem-11-1-i": ("Cox Theorem 11.1(i): integrality of ideal j-values", "Prove integrality of ideal j-values through either singular-modulus integrality or the book's nonsquare-norm argument. The independent class field construction and Part (ii) are outside this target. Main remains an aggregate entry module; the book route remains a planning skeleton."),
}

SEED_RULES = {
    "fm-nt": {"id": "fm-nt", "pattern": "XYin/ForMathlib/NumberTheory/**/*.lean", "projectId": "fm-number-theory", "approachId": "fm-j"},
    "mmero-sheaf": {"id": "mmero-sheaf", "pattern": "XYin/PhD/Test/MMeromorphic/Sheaf*.lean", "projectId": "foundation-modular", "approachId": "mmero-sheaf"},
    "cox-main": {"id": "cox-main", "pattern": "XYin/PhD/Cox/Theorem11_1/**/*.lean", "projectId": "cox-11-1", "approachId": "cox-main"},
}


def available_id(preferred: str, rows: list[dict]) -> str:
    used = {row["id"] for row in rows}
    candidate, suffix = preferred, 2
    while candidate in used:
        candidate = f"{preferred}-{suffix}"
        suffix += 1
    return candidate


def migrate_config(config: dict) -> tuple[dict, dict]:
    """Return an independent configuration and a report without filesystem writes."""
    errors = validate_config(config)
    if errors:
        raise ValueError("Invalid configuration: " + "; ".join(errors))
    result = deepcopy(config)
    report = {"changed": False, "changes": [], "warnings": []}
    if config.get("structureVersion") == 2:
        return result, report
    changes, warnings = report["changes"], report["warnings"]
    topics: dict[str, str | None] = {}
    target_ids: dict[tuple[str, str], str | None] = {}
    moved: dict[str, str] = {}
    classified: set[str] = set()

    def topic(key: str) -> str | None:
        if key in topics:
            return topics[key]
        parent_id, label, description = TOPICS[key]
        parent = next((p for p in result["projects"] if p["id"] == parent_id), None)
        if parent is None:
            warnings.append(f"Retained existing structure: parent project {parent_id!r} is absent.")
            topics[key] = None
            return None
        matches = [p for p in result["projects"] if p["parentId"] == parent_id
                   and p["categoryId"] == parent["categoryId"] and p["label"] == label]
        if len(matches) > 1:
            warnings.append(f"Retained existing structure: more than one {label!r} child exists under {parent_id!r}.")
            topics[key] = None
            return None
        if matches:
            topics[key] = matches[0]["id"]
        else:
            ident = available_id(key, result["projects"])
            result["projects"].append({"id": ident, "categoryId": parent["categoryId"],
                                       "parentId": parent_id, "label": label,
                                       "description": description})
            topics[key] = ident
            changes.append(f"Added topic {ident!r} under {parent_id!r}.")
        return topics[key]

    def target(key: str, project_id: str) -> str | None:
        cache_key = (key, project_id)
        if cache_key in target_ids:
            return target_ids[cache_key]
        label, description = TARGETS[key]
        rows = result.setdefault("targets", [])
        matches = [t for t in rows if t["projectId"] == project_id and t["label"] == label]
        if len(matches) > 1:
            warnings.append(f"Retained existing group: more than one target {label!r} exists in {project_id!r}.")
            target_ids[cache_key] = None
        elif matches:
            target_ids[cache_key] = matches[0]["id"]
        else:
            ident = available_id(key, rows)
            rows.append({"id": ident, "projectId": project_id, "label": label,
                         "description": description})
            target_ids[cache_key] = ident
            changes.append(f"Added target {ident!r} in {project_id!r}.")
        return target_ids[cache_key]

    for group in result["approaches"]:
        if group["id"] not in GROUPS:
            continue
        owner, topic_key, kind, target_key = GROUPS[group["id"]]
        if group["projectId"] != owner or "kind" in group or "targetId" in group:
            warnings.append(f"Retained customised group {group['id']!r}: its owner or semantic fields were already changed.")
            continue
        if kind == "approach" and group["role"] == "shared":
            warnings.append(f"Retained customised group {group['id']!r}: its shared role cannot be converted to an alternative approach without changing that role.")
            continue
        destination = topic(topic_key) if topic_key else owner
        if destination is None:
            continue
        target_id = target(target_key, destination) if target_key else None
        if target_key and target_id is None:
            continue
        group.update(projectId=destination, kind=kind, targetId=target_id)
        classified.add(group["id"])
        if destination != owner:
            moved[group["id"]] = destination
        changes.append(f"Classified {group['id']!r} as {kind} in {destination!r}.")

    # Move ownership only: manual path patterns, ordering, and group selections
    # are preserved. In particular, no override is reclassified by its path.
    for rule in result["assignments"]:
        if rule["approachId"] in moved:
            rule["projectId"] = moved[rule["approachId"]]
    for path, override in result["overrides"].items():
        if override["approachId"] in moved:
            override["projectId"] = moved[override["approachId"]]
            changes.append(f"Updated only the owner of the retained manual group selection for {path!r}.")

    rule_ids = {r["id"] for r in result["assignments"]}

    def rule(ident: str, pattern: str, project: str, group: str | None) -> dict:
        candidate, suffix = ident, 2
        while candidate in rule_ids:
            candidate = f"{ident}-{suffix}"
            suffix += 1
        rule_ids.add(candidate)
        return {"id": candidate, "pattern": pattern, "projectId": project, "approachId": group}

    refined = []
    originals = {r["id"]: r for r in config["assignments"]}
    for current in result["assignments"]:
        ident = current["id"]
        seed = SEED_RULES.get(ident)
        if not seed:
            refined.append(current)
            continue
        if originals[ident] != seed:
            warnings.append(f"Retained customised matching rule {ident!r}; its pattern, priority and selected group were not refined.")
            refined.append(current)
            continue
        needed = {"fm-nt": {"fm-j"}, "mmero-sheaf": {"mmero-sheaf", "mmero-common"},
                  "cox-main": {"cox-main"}}[ident]
        if not needed <= classified:
            warnings.append(f"Retained matching rule {ident!r}: a related group has custom semantics or an ambiguous destination.")
            refined.append(current)
            continue
        if ident == "fm-nt":
            current.update(projectId="fm-number-theory", approachId=None)
            refined.append(current)
            for suffix, pattern in [
                ("j-function", "ModularFunctions/JFunction/**/*.lean"),
                ("delta", "ModularForms/Discriminant/QExpansion.lean"),
                ("eisenstein", "ModularForms/EisensteinSeries/QExpansion.lean"),
            ]:
                refined.append(rule("structure-fm-" + suffix, "XYin/ForMathlib/NumberTheory/" + pattern,
                                    moved["fm-j"], "fm-j"))
        elif ident == "mmero-sheaf":
            current.update(projectId=moved["mmero-common"], approachId="mmero-common")
            refined.append(current)
            for name in ("SheafChecks", "SheafOpenField"):
                refined.append(rule("structure-" + name.lower(),
                                    "XYin/PhD/Test/MMeromorphic/" + name + ".lean",
                                    moved["mmero-sheaf"], "mmero-sheaf"))
        else:
            current.update(projectId="cox-11-1", approachId=None)
            refined.append(current)
            class_field = topic("cox-11-1-class-field")
            if class_field is not None:
                for name in ("ClassField", "Chebotarev"):
                    refined.append(rule("structure-cox-" + name.lower(),
                                        "XYin/PhD/Cox/Theorem11_1/" + name + "*.lean",
                                        class_field, None))
            refined.append(rule("structure-cox-singular-modulus",
                                "XYin/PhD/Cox/Theorem11_1/SingularModulusBridge.lean",
                                moved["cox-main"], "cox-main"))
        changes.append(f"Refined unchanged seed rule {ident!r} in place; later matching rules retain priority.")
    result["assignments"] = refined
    result["structureVersion"] = 2
    changes.append("Recorded structureVersion 2; future scans will not repeat this migration.")
    errors = validate_config(result)
    if errors:
        raise ValueError("The proposed migration is invalid: " + "; ".join(errors))
    report["changed"] = result != config
    return result, report


def _backup(path: Path, raw: bytes) -> Path:
    directory = path.parent / "backups"
    directory.mkdir(exist_ok=True)
    if directory.is_symlink():
        raise ValueError("The configuration backup directory must not be a symbolic link.")
    backup = directory / ("config-before-structure-v2-" + hashlib.sha256(raw).hexdigest() + ".json")
    try:
        with backup.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    except FileExistsError:
        if backup.is_symlink() or backup.read_bytes() != raw:
            raise ValueError("The existing configuration backup does not match the original bytes.")
    return backup


def migrate_repository(repo_root: Path | str, *, apply: bool = False) -> dict:
    path = Path(repo_root).resolve() / "progress" / "config.json"
    raw = path.read_bytes()
    config, report = migrate_config(json.loads(raw))
    report.update(applied=False, backup=None)
    if not apply or not report["changed"]:
        return report
    new_raw = (json.dumps(config, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    if path.read_bytes() != raw:
        raise ConfigConflict("The configuration changed during migration preparation; no configuration was replaced.")
    backup = _backup(path, raw)
    if path.read_bytes() != raw:
        raise ConfigConflict("The configuration changed before migration could be saved; no configuration was replaced. The earlier version is backed up.")
    _atomic_write(path, new_raw)
    report.update(applied=True, backup=str(backup))
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parent.parent)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Preview changes without writing files (the default).")
    mode.add_argument("--apply", action="store_true", help="Back up the exact original configuration, then apply the migration.")
    args = parser.parse_args()
    try:
        report = migrate_repository(args.repo, apply=args.apply)
    except (OSError, ValueError, ConfigConflict) as exc:
        parser.error(str(exc))
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
