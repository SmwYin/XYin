"""Run with python3 -B -m unittest discover -s progress -p 'test_structure.py'."""
from copy import deepcopy
from fnmatch import fnmatchcase
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from generate import ConfigConflict, validate_config
from migrate_structure import migrate_config, migrate_repository


def fixture():
    owners = {
        "fm-number-theory": ["fm-qexp", "fm-laurent", "fm-j"],
        "fm-linear-algebra": ["fm-hnf"], "fm-ring-theory": ["fm-coeffs"],
        "foundation-qexp": ["phd-qexp"], "foundation-laurent": ["phd-laurent"],
        "foundation-modular": ["mf-production", "mf-prototype", "mmero-uhp",
                               "mmero-charts", "mmero-fraction", "mmero-sheaf", "mmero-common"],
        "foundation-integral": ["phd-integral"], "foundation-j": ["phd-j"],
        "foundation-hnf": ["hnf-rank-two", "hnf-general"],
        "cox-11bc": ["cox-core"], "cox-11-1": ["cox-main", "cox-book"],
        "modular-curve": ["curve-local", "curve-aintlib"],
    }
    config = {"schemaVersion": 1,
              "categories": [{"id": "phd", "label": "My PhD", "description": "Keep this"},
                             {"id": "formathlib", "label": "My library", "description": "Keep this too"}],
              "projects": [{"id": "foundation", "categoryId": "phd", "parentId": None,
                            "label": "My foundation", "description": "Custom parent"}],
              "approaches": [], "environments": [
                  {"id": "xyin", "label": "XYin", "toolchain": "preserved", "note": "Preserve environment"},
                  {"id": "aintlib", "label": "AINTLIB", "toolchain": "separate", "note": "Keep separate"}],
              "assignments": [], "overrides": {}, "relations": [], "migrations": [],
              "discoveredForMathlibDirectories": ["Analysis", "NumberTheory"]}
    for owner, groups in owners.items():
        config["projects"].append({"id": owner, "categoryId": "formathlib" if owner.startswith("fm-") else "phd",
                                   "parentId": "foundation" if owner.startswith("foundation-") else None,
                                   "label": "Custom " + owner, "description": "Retain original " + owner})
        for ident in groups:
            config["approaches"].append({"id": ident, "projectId": owner, "label": "Custom " + ident,
                                         "description": "Keep all notes " + ident,
                                         "environmentId": "aintlib" if ident == "curve-aintlib" else "xyin",
                                         "role": "shared" if ident.startswith("fm-") or ident == "mmero-common" else "active",
                                         "entryModules": ["XYin.OriginalEntry"]})
    config["assignments"] = [
        {"id": "fm-nt", "pattern": "XYin/ForMathlib/NumberTheory/**/*.lean", "projectId": "fm-number-theory", "approachId": "fm-j"},
        {"id": "fm-qe", "pattern": "XYin/ForMathlib/NumberTheory/ModularForms/QExpansion/**/*.lean", "projectId": "fm-number-theory", "approachId": "fm-qexp"},
        {"id": "cox-main", "pattern": "XYin/PhD/Cox/Theorem11_1/**/*.lean", "projectId": "cox-11-1", "approachId": "cox-main"},
        {"id": "cox-book", "pattern": "XYin/PhD/Cox/Theorem11_1/Integrality.lean", "projectId": "cox-11-1", "approachId": "cox-book"},
        {"id": "mmero-all", "pattern": "XYin/PhD/Test/MMeromorphic/**/*.lean", "projectId": "foundation-modular", "approachId": "mmero-common"},
        {"id": "mmero-sheaf", "pattern": "XYin/PhD/Test/MMeromorphic/Sheaf*.lean", "projectId": "foundation-modular", "approachId": "mmero-sheaf"},
        {"id": "mmero-reference", "pattern": "XYin/PhD/Test/MMeromorphic/Reference/**/*.lean", "projectId": "foundation-modular", "approachId": "mmero-sheaf"},
    ]
    pairs = [("phd-qexp", "fm-qexp", "mirror"), ("phd-laurent", "fm-laurent", "mirror"),
             ("fm-coeffs", "phd-integral", "generalizes"), ("phd-j", "fm-j", "mirror"),
             ("hnf-general", "fm-hnf", "mirror"), ("hnf-rank-two", "hnf-general", "specializes"),
             ("mf-prototype", "mf-production", "partial_integration"),
             ("mmero-fraction", "mmero-charts", "equivalent_scope"),
             ("mmero-common", "mmero-sheaf", "complementary"),
             ("cox-book", "cox-main", "alternative"), ("curve-local", "curve-aintlib", "complementary")]
    config["relations"] = [{"id": f"relation-{i}", "fromApproachId": a, "toApproachId": b,
                             "kind": kind, "note": "Preserve exact scope note " + str(i)}
                            for i, (a, b, kind) in enumerate(pairs)]
    config["migrations"] = [{"id": "hnf", "title": "My migration", "sourcePaths": ["XYin/PhD/HNF.lean"],
                              "targetPaths": ["XYin/ForMathlib/HNF.lean"], "stage": "preparing",
                              "notes": "No verified claim", "consumerProjectIds": ["foundation-hnf"],
                              "adoptedProjectIds": []}]
    return config


def by_id(config, key, ident):
    return next(row for row in config[key] if row["id"] == ident)


def assigned(config, path):
    if path in config["overrides"]:
        return config["overrides"][path]
    # The examples below exercise direct children of recursive patterns as well
    # as named files. **/ can match zero directory components.
    matches = [r for r in config["assignments"] if fnmatchcase(path, r["pattern"])
               or fnmatchcase(path, r["pattern"].replace("**/", ""))]
    return matches[-1] if matches else None


class StructureMigrationTests(unittest.TestCase):
    def test_semantic_groups_and_existing_metadata_are_preserved(self):
        original = fixture()
        before = deepcopy(original)
        result, report = migrate_config(original)
        self.assertEqual(original, before)
        self.assertEqual(validate_config(result), [])
        self.assertTrue(report["changed"])
        self.assertEqual(report["warnings"], [])
        self.assertEqual(result["structureVersion"], 2)
        self.assertEqual(result["projects"][:len(original["projects"])], original["projects"])
        for key in ("categories", "environments", "relations", "migrations", "discoveredForMathlibDirectories"):
            self.assertEqual(result[key], original[key], key)
        self.assertEqual(len(result["approaches"]), 23)
        for group in original["approaches"]:
            migrated = by_id(result, "approaches", group["id"])
            for key in ("id", "label", "description", "environmentId", "role", "entryModules"):
                self.assertEqual(migrated[key], group[key], (group["id"], key))
        routes = {g["id"] for g in result["approaches"] if g["kind"] == "approach"}
        self.assertEqual(routes, {"mf-production", "mf-prototype", "mmero-charts", "mmero-fraction", "cox-main", "cox-book"})
        self.assertEqual(len(result["targets"]), 3)
        for a, b in (("mf-production", "mf-prototype"), ("mmero-charts", "mmero-fraction"), ("cox-main", "cox-book")):
            left, right = (by_id(result, "approaches", ident) for ident in (a, b))
            self.assertEqual(left["targetId"], right["targetId"])
            self.assertEqual(left["projectId"], right["projectId"])
        self.assertEqual(by_id(result, "approaches", "mmero-common")["kind"], "bridge")
        self.assertNotEqual(by_id(result, "approaches", "hnf-rank-two")["projectId"], by_id(result, "approaches", "hnf-general")["projectId"])
        self.assertNotEqual(by_id(result, "approaches", "curve-local")["projectId"], by_id(result, "approaches", "curve-aintlib")["projectId"])

    def test_refined_paths_separate_targets_topics_and_bridges(self):
        result, _ = migrate_config(fixture())
        examples = {
            "XYin/ForMathlib/NumberTheory/Other.lean": ("fm-number-theory", None),
            "XYin/ForMathlib/NumberTheory/ModularFunctions/JFunction/Basic.lean": ("fm-number-theory-j", "fm-j"),
            "XYin/ForMathlib/NumberTheory/ModularForms/Discriminant/QExpansion.lean": ("fm-number-theory-j", "fm-j"),
            "XYin/ForMathlib/NumberTheory/ModularForms/QExpansion/Basic.lean": ("fm-number-theory-qexp", "fm-qexp"),
            "XYin/PhD/Cox/Theorem11_1/Main.lean": ("cox-11-1", None),
            "XYin/PhD/Cox/Theorem11_1/ClassFieldLocal.lean": ("cox-11-1-class-field", None),
            "XYin/PhD/Cox/Theorem11_1/Chebotarev.lean": ("cox-11-1-class-field", None),
            "XYin/PhD/Cox/Theorem11_1/SingularModulusBridge.lean": ("cox-11-1-integrality", "cox-main"),
            "XYin/PhD/Cox/Theorem11_1/Integrality.lean": ("cox-11-1-integrality", "cox-book"),
            "XYin/PhD/Test/MMeromorphic/SheafEquivalence.lean": ("foundation-modular-bridges", "mmero-common"),
            "XYin/PhD/Test/MMeromorphic/SheafLocalBridge.lean": ("foundation-modular-bridges", "mmero-common"),
            "XYin/PhD/Test/MMeromorphic/SheafChecks.lean": ("foundation-modular-sheaf", "mmero-sheaf"),
            "XYin/PhD/Test/MMeromorphic/SheafOpenField.lean": ("foundation-modular-sheaf", "mmero-sheaf"),
            "XYin/PhD/Test/MMeromorphic/Reference/Basic.lean": ("foundation-modular-sheaf", "mmero-sheaf"),
        }
        for path, expected in examples.items():
            selected = assigned(result, path)
            self.assertEqual((selected["projectId"], selected["approachId"]), expected, path)

    def test_later_manual_priority_and_overrides_survive(self):
        config = fixture()
        path = "XYin/PhD/Test/MMeromorphic/SheafEquivalence.lean"
        config["assignments"].append({"id": "manual", "pattern": path, "projectId": "foundation", "approachId": None})
        config["overrides"] = {
            path: {"projectId": "foundation-modular", "approachId": "mmero-sheaf"},
            "XYin/Manual.lean": {"projectId": "foundation", "approachId": None},
        }
        result, _ = migrate_config(config)
        self.assertEqual(result["assignments"][-1], config["assignments"][-1])
        self.assertEqual(result["overrides"][path], {"projectId": "foundation-modular-sheaf", "approachId": "mmero-sheaf"})
        self.assertEqual(result["overrides"]["XYin/Manual.lean"], config["overrides"]["XYin/Manual.lean"])
        self.assertEqual(set(result["overrides"]), set(config["overrides"]))
        del result["overrides"][path]
        self.assertEqual(assigned(result, path)["id"], "manual")

    def test_customised_seed_patterns_are_not_refined(self):
        config = fixture()
        for ident in ("fm-nt", "mmero-sheaf", "cox-main"):
            by_id(config, "assignments", ident)["pattern"] = "XYin/Custom/" + ident + "*.lean"
        result, report = migrate_config(config)
        self.assertEqual([r["id"] for r in result["assignments"]], [r["id"] for r in config["assignments"]])
        for old, new in zip(config["assignments"], result["assignments"]):
            self.assertEqual(old["pattern"], new["pattern"])
            self.assertEqual(old["approachId"], new["approachId"])
        self.assertEqual(sum("customised matching rule" in w for w in report["warnings"]), 3)

    def test_unknown_and_manually_typed_or_relocated_groups_are_untouched(self):
        config = fixture()
        unknown = deepcopy(by_id(config, "approaches", "phd-qexp"))
        unknown.update(id="my-own-route", label="Keep unknown")
        config["approaches"].append(unknown)
        by_id(config, "approaches", "phd-qexp")["projectId"] = "foundation"
        by_id(config, "approaches", "fm-j").update(kind="library", targetId=None)
        result, report = migrate_config(config)
        for ident in ("my-own-route", "phd-qexp", "fm-j"):
            self.assertEqual(by_id(result, "approaches", ident), by_id(config, "approaches", ident))
        self.assertEqual(by_id(result, "assignments", "fm-nt"), by_id(config, "assignments", "fm-nt"))
        self.assertTrue(any("fm-j" in w for w in report["warnings"]))

    def test_shared_role_is_not_silently_changed_for_an_approach(self):
        config = fixture()
        by_id(config, "approaches", "mf-prototype")["role"] = "shared"
        result, report = migrate_config(config)
        self.assertEqual(by_id(result, "approaches", "mf-prototype"), by_id(config, "approaches", "mf-prototype"))
        self.assertTrue(any("shared role" in w for w in report["warnings"]))

    def test_reuses_unambiguous_child_and_keeps_its_description(self):
        config = fixture()
        child = {"id": "my-j-topic", "categoryId": "formathlib", "parentId": "fm-number-theory",
                 "label": "j-function", "description": "My own notes"}
        config["projects"].append(child)
        result, _ = migrate_config(config)
        self.assertEqual(by_id(result, "projects", "my-j-topic"), child)
        self.assertEqual(by_id(result, "approaches", "fm-j")["projectId"], "my-j-topic")
        self.assertEqual(sum(p["parentId"] == "fm-number-theory" and p["label"] == "j-function" for p in result["projects"]), 1)

    def test_ambiguous_child_is_reported_without_guessing(self):
        config = fixture()
        for ident in ("one", "two"):
            config["projects"].append({"id": ident, "categoryId": "formathlib", "parentId": "fm-number-theory", "label": "j-function", "description": "Keep"})
        result, report = migrate_config(config)
        self.assertEqual(by_id(result, "approaches", "fm-j"), by_id(config, "approaches", "fm-j"))
        self.assertEqual(by_id(result, "assignments", "fm-nt"), by_id(config, "assignments", "fm-nt"))
        self.assertTrue(any("more than one" in w for w in report["warnings"]))

    def test_project_target_and_rule_id_collisions_do_not_replace_rows(self):
        config = fixture()
        config["projects"].append({"id": "fm-number-theory-j", "categoryId": "phd", "parentId": None, "label": "Unrelated", "description": "Do not reuse"})
        config["targets"] = [{"id": "modular-function-api", "projectId": "foundation", "label": "Unrelated target", "description": "Keep"}]
        config["assignments"].append({"id": "structure-fm-j-function", "pattern": "XYin/My.lean", "projectId": "foundation", "approachId": None})
        result, _ = migrate_config(config)
        self.assertEqual(by_id(result, "projects", "fm-number-theory-j"), config["projects"][-1])
        self.assertEqual(by_id(result, "approaches", "fm-j")["projectId"], "fm-number-theory-j-2")
        self.assertEqual(result["targets"][0], config["targets"][0])
        self.assertEqual(by_id(result, "approaches", "mf-production")["targetId"], "modular-function-api-2")
        self.assertEqual(result["assignments"][-1], config["assignments"][-1])
        self.assertEqual(assigned(result, "XYin/ForMathlib/NumberTheory/ModularFunctions/JFunction/Basic.lean")["id"], "structure-fm-j-function-2")

    def test_idempotent_version_marker_preserves_later_manual_changes(self):
        result, _ = migrate_config(fixture())
        result["projects"][-1]["label"] = "My later edit"
        result["assignments"].pop()
        again, report = migrate_config(result)
        self.assertEqual(again, result)
        self.assertEqual(report, {"changed": False, "changes": [], "warnings": []})


class StructurePersistenceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        (self.root / "progress").mkdir()
        self.path = self.root / "progress/config.json"
        self.raw = ("  " + json.dumps(fixture(), ensure_ascii=False, separators=(",", ":")) + "\n\n").encode()
        self.path.write_bytes(self.raw)

    def tearDown(self):
        self.temporary.cleanup()

    def test_default_cli_is_read_only(self):
        completed = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("migrate_structure.py")), "--repo", str(self.root)], check=True, capture_output=True, text=True)
        report = json.loads(completed.stdout)
        self.assertTrue(report["changed"])
        self.assertFalse(report["applied"])
        self.assertEqual(self.path.read_bytes(), self.raw)
        self.assertEqual([p.name for p in self.path.parent.iterdir()], ["config.json"])

    def test_apply_keeps_exact_hash_named_backup_and_is_idempotent(self):
        report = migrate_repository(self.root, apply=True)
        backup = Path(report["backup"])
        self.assertEqual(backup.read_bytes(), self.raw)
        self.assertIn(hashlib.sha256(self.raw).hexdigest(), backup.name)
        saved = self.path.read_bytes()
        self.assertEqual(json.loads(saved)["structureVersion"], 2)
        repeated = migrate_repository(self.root, apply=True)
        self.assertFalse(repeated["applied"])
        self.assertEqual(self.path.read_bytes(), saved)
        self.assertEqual(list(backup.parent.iterdir()), [backup])

    def test_concurrent_edit_before_commit_is_preserved(self):
        import migrate_structure
        real_backup = migrate_structure._backup
        concurrent = self.raw + b" \n"

        def race(path, raw):
            backup = real_backup(path, raw)
            path.write_bytes(concurrent)
            return backup

        with patch("migrate_structure._backup", side_effect=race):
            with self.assertRaises(ConfigConflict):
                migrate_repository(self.root, apply=True)
        self.assertEqual(self.path.read_bytes(), concurrent)
        self.assertEqual(next((self.path.parent / "backups").iterdir()).read_bytes(), self.raw)


if __name__ == "__main__":
    unittest.main()
