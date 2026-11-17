"""Exact source and historical evidence for external import classification."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from import_resolution import BRIDGE_DIRECTORY, BRIDGE_PREFIX, collect_import_resolution


class ImportResolutionTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.environment = patch.dict(os.environ, {"ELAN_HOME": str(self.root / "elan")})
        self.environment.start()
        self.addCleanup(self.environment.stop)

    def write(self, path, content=""):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content)
        return target

    def source(self, path, *modules):
        return {"path": path, "module": path[:-5].replace("/", "."),
                "sha256": hashlib.sha256(path.encode()).hexdigest(),
                "importEntries": [{"module": module, "line": i + 1} for i, module in enumerate(modules)]}

    def bridge_receipt(self, files):
        self.write(BRIDGE_DIRECTORY + "RunAINTLIBBridge.py",
                   'AINTLIB_REV = "a"\nMATHLIB_REV = "m"\nTOOLCHAIN = "bridge-version"\n')
        receipt = {"build_exit_code": 0, "aintlib_revision": "a", "mathlib_revision": "m",
                   "toolchain": "bridge-version",
                   "source_sha256": {file["path"].removeprefix(BRIDGE_PREFIX): file["sha256"] for file in files}}
        self.write(BRIDGE_DIRECTORY + "AINTLIBBridgeReceipt.json", json.dumps(receipt))
        return receipt

    def collect(self, files):
        return collect_import_resolution(self.root, files, "leanprover/lean4:test")["externalModules"]

    def test_installed_toolchain_requires_exact_source_and_preserves_quoted_names(self):
        self.write("elan/toolchains/leanprover--lean4---test/src/lean/Lean/Meta/Native.lean")
        source = self.source("XYin/Main.lean", "«Lean».Meta.Native", "Lean.Meta.Typo", "«Lean.Meta.Native»")
        facts = self.collect([source])
        self.assertEqual(len(facts), 1)
        self.assertEqual(facts[0]["module"], "«Lean».Meta.Native")
        self.assertEqual(facts[0]["sourcePath"], source["path"])
        self.assertEqual(facts[0]["evidenceKind"], "installed-source")

    def test_installed_package_respects_source_directory_and_local_precedence(self):
        self.write("lake-manifest.json", json.dumps({"packages": [{"name": "example"}]}))
        self.write(".lake/packages/example/lakefile.toml", '[[lean_lib]]\nname = "Example"\nsrcDir = "src"\n')
        self.write(".lake/packages/example/src/Example/Basic.lean")
        self.write(".lake/packages/example/src/Example/Local.lean")
        files = [self.source("XYin/Main.lean", "Example.Basic", "Example.Missing", "Example.Local"),
                 {**self.source("XYin/Local.lean"), "module": "Example.Local"}]
        before = deepcopy(files)
        facts = self.collect(files)
        self.assertEqual([fact["module"] for fact in facts], ["Example.Basic"])
        self.assertEqual(facts[0]["package"], "example")
        self.assertEqual(files, before)

    def test_matching_bridge_receipt_records_external_modules_only(self):
        files = [self.source(BRIDGE_PREFIX + "Main.lean", "ModularCurves.EllipticCurve.GroupLaw",
                             "AINTLIBDrafts.Basic", "Mathlib.Basic")]
        self.bridge_receipt(files)
        facts = self.collect(files)
        self.assertEqual(len(facts), 1)
        self.assertEqual(facts[0]["module"], "ModularCurves.EllipticCurve.GroupLaw")
        self.assertEqual(facts[0]["sourcePrefix"], BRIDGE_PREFIX)
        self.assertEqual(facts[0]["evidenceKind"], "historical-build")
        self.assertEqual(facts[0]["environment"], "aintlib-bridge")

    def test_changed_draft_does_not_inherit_historical_dependency_evidence(self):
        files = [self.source(BRIDGE_PREFIX + "Main.lean", "ModularCurves.Known")]
        self.bridge_receipt(files)
        files[0]["sha256"] = "changed"
        files[0]["importEntries"] = [{"module": "ModularCurves.New", "line": 1}]
        self.assertEqual(self.collect(files), [])

    def test_failed_or_mismatched_receipt_is_not_external_evidence(self):
        files = [self.source(BRIDGE_PREFIX + "Main.lean", "ModularCurves.Known")]
        receipt = self.bridge_receipt(files)
        for key, value in (("build_exit_code", 1), ("build_exit_code", False),
                           ("aintlib_revision", "different"), ("mathlib_revision", "different"),
                           ("toolchain", "different")):
            self.write(BRIDGE_DIRECTORY + "AINTLIBBridgeReceipt.json", json.dumps({**receipt, key: value}))
            self.assertEqual(self.collect(files), [], (key, value))

    def test_nested_drafts_and_main_toolchain_do_not_supply_bridge_evidence(self):
        self.write("elan/toolchains/leanprover--lean4---test/src/lean/Lean.lean")
        files = [self.source(BRIDGE_PREFIX + "Nested/Main.lean", "ModularCurves.Known"),
                 self.source(BRIDGE_PREFIX + "Main.lean", "Lean")]
        self.bridge_receipt(files)
        self.assertEqual(self.collect(files), [])

    def test_unavailable_or_invalid_external_metadata_does_not_break_scan(self):
        self.write("lake-manifest.json", "invalid JSON")
        self.write(BRIDGE_DIRECTORY + "AINTLIBBridgeReceipt.json", "invalid JSON")
        self.assertEqual(self.collect([self.source("XYin/Main.lean", "Lean.Missing")]), [])


if __name__ == "__main__":
    unittest.main()
