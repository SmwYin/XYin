"""Read-only evidence for imports outside the dashboard's source inventory."""
from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import re

try:
    import tomllib
except ModuleNotFoundError:  # Python 3.10 can still inspect ordinary package roots.
    tomllib = None


BRIDGE_DIRECTORY = "XYin/PhD/ModularCurves/ModularPolynomialCurve/"
BRIDGE_PREFIX = BRIDGE_DIRECTORY + "AINTLIBDrafts/"


def module_parts(name: str) -> tuple[str, ...]:
    parts, text, quoted = [], "", False
    for character in name:
        if character == "«" and not quoted:
            quoted = True
        elif character == "»" and quoted:
            quoted = False
        elif character == "." and not quoted:
            parts.append(text)
            text = ""
        else:
            text += character
    return (*parts, text)


def _module_file(directory: Path, parts: tuple[str, ...]) -> Path | None:
    if any(not part or part in (".", "..") or "/" in part or "\\" in part for part in parts):
        return None
    candidate = directory.joinpath(*parts[:-1], parts[-1] + ".lean")
    if candidate.is_file() and candidate.resolve().is_relative_to(directory.resolve()):
        return candidate
    return None


def _package_roots(root: Path) -> list[tuple[str, Path]]:
    try:
        manifest = json.loads((root / "lake-manifest.json").read_text())
        directory = root / manifest.get("packagesDir", ".lake/packages")
        if not directory.resolve().is_relative_to(root):
            return []
        result = []
        for package in manifest.get("packages", []):
            name = package.get("name", "")
            if not re.fullmatch(r"[A-Za-z0-9_-]+", name) or name == "mathlib":
                continue
            package_root = directory / name
            if not package_root.is_dir():
                continue
            source_dirs = {"."}
            try:
                config = tomllib.loads((package_root / "lakefile.toml").read_text()) if tomllib else {}
                source_dirs.add(config.get("srcDir", "."))
                source_dirs.update(lib.get("srcDir", config.get("srcDir", "."))
                                   for lib in config.get("lean_lib", []))
            except (OSError, ValueError, TypeError, AttributeError):
                pass
            for source_dir in sorted(d for d in source_dirs if isinstance(d, str)):
                candidate = package_root / source_dir
                if candidate.resolve().is_relative_to(package_root.resolve()):
                    result.append((name, candidate))
        return result
    except (OSError, ValueError, TypeError, AttributeError):
        return []


def _recorded_bridge_modules(root: Path, files: list[dict]) -> list[dict]:
    """A matching historical build identifies external modules, not today's build."""
    receipt_path = BRIDGE_DIRECTORY + "AINTLIBBridgeReceipt.json"
    try:
        receipt = json.loads((root / receipt_path).read_text())
        script = ast.parse((root / (BRIDGE_DIRECTORY + "RunAINTLIBBridge.py")).read_text())
        constants = {}
        for statement in script.body:
            if isinstance(statement, ast.Assign) and isinstance(statement.value, ast.Constant):
                for target in statement.targets:
                    if isinstance(target, ast.Name):
                        constants[target.id] = statement.value.value
        if type(receipt.get("build_exit_code")) is not int or receipt["build_exit_code"] != 0:
            return []
        for key, constant in (("aintlib_revision", "AINTLIB_REV"),
                              ("mathlib_revision", "MATHLIB_REV"), ("toolchain", "TOOLCHAIN")):
            if not constants.get(constant) or receipt.get(key) != constants[constant]:
                return []
        hashes = receipt.get("source_sha256", {})
        modules = {}
        for file in files:
            if not file["path"].startswith(BRIDGE_PREFIX):
                continue
            name = file["path"][len(BRIDGE_PREFIX):]
            if "/" in name or hashes.get(name) != file["sha256"]:
                continue
            for entry in file.get("importEntries", []):
                parts = module_parts(entry["module"])
                if parts[0] == "ModularCurves":
                    modules.setdefault(parts, entry["module"])
        return [{"module": modules[parts], "package": "AINTLIB", "environment": "aintlib-bridge",
                 "sourcePrefix": BRIDGE_PREFIX, "evidenceKind": "historical-build",
                 "evidencePath": receipt_path} for parts in sorted(modules)]
    except (OSError, ValueError, TypeError, KeyError, AttributeError, SyntaxError):
        return []


def collect_import_resolution(root: Path, files: list[dict], toolchain: str) -> dict:
    """Only recognise exact modules with source or matching receipt evidence.

    Missing dependencies are not installed and no Lean/Lake command is run.
    Facts from the main environment are scoped to the importing source file.
    """
    root = root.resolve()
    facts = _recorded_bridge_modules(root, files)
    packages = _package_roots(root)
    elan_root = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    lean_source = None
    if re.fullmatch(r"[A-Za-z0-9_+./:-]+", toolchain):
        directory = toolchain.replace("/", "--").replace(":", "---")
        lean_source = elan_root / "toolchains" / directory / "src/lean"
    known_local = {module_parts(file["module"]) for file in files}
    for file in files:
        if file["path"].startswith(BRIDGE_PREFIX):
            continue
        seen = set()
        for entry in file.get("importEntries", []):
            parts = module_parts(entry["module"])
            if parts in seen or parts in known_local or parts[0] == "Mathlib":
                continue
            seen.add(parts)
            roots = [("Lean toolchain", lean_source)] if lean_source and parts[0] in {"Lean", "Init", "Std"} else packages
            for package, directory in roots:
                target = _module_file(directory, parts)
                if target:
                    facts.append({"module": entry["module"], "package": package,
                                  "sourcePath": file["path"], "environment": "xyin",
                                  "evidenceKind": "installed-source",
                                  "evidencePath": str(target.relative_to(root)) if target.is_relative_to(root) else str(target)})
                    break
    return {"version": 1, "externalModules": facts}
