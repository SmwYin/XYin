#!/usr/bin/env python3
"""Compare the declaration ledger with the built ForMathlib modules in its scope."""

import argparse
import csv
import io
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "progress" / "forMathlib-review.tsv"

# A declaration range distinguishes source declarations from auxiliary proof terms.
# Local notation may also have a range, including its macro and unexpander.
INVENTORY = """
import Lean
import XYin.ForMathlib

open Lean
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless (`XYin.ForMathlib).isPrefixOf m do continue
    for ci in md.constants do
      if let some r ← findDeclarationRanges? ci.name then
        IO.println s!"{m}\\t{ci.name}\\t{r.selectionRange.pos.line}"
"""


def inventory():
    output = subprocess.check_output(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=INVENTORY, text=True
    )
    for entry in output.splitlines():
        module, name, line = entry.split("\t")
        path = module.replace(".", "/") + ".lean"
        yield name, path, int(line)


def cox_dependencies():
    """Follow local constants in the types and bodies of both Cox proofs."""
    program = """
import Lean
import XYin.PhD.Cox.Theorem11_1.Main

open Lean
run_cmd do
  let env ← getEnv
  for root in [`Cox.theorem_11_1_i, `Cox.theorem_11_1_ii] do
    unless env.contains root do throwError "Missing {root}"
    let mut stack := [root]
    let mut seen : NameSet := {}
    while !stack.isEmpty do
      let n := stack.head!
      stack := stack.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      unless (`XYin).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      let some c := env.find? n | continue
      IO.println s!"{root}\\t{n}"
      stack := c.getUsedConstantsAsSet.toList ++ stack
"""
    output = subprocess.check_output(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=program, text=True
    )
    uses = {}
    for line in output.splitlines():
        root, name = line.split("\t")
        uses.setdefault(name, []).append(root.rsplit("_", 1)[1])
    return uses


def check(rows, entries):
    errors = []
    if not rows:
        return ["The declaration ledger is empty"]
    ids = set()
    expected = {}
    scope = set()
    retired = set()
    for row in rows:
        ident = row["编号"]
        if not ident or ident in ids:
            errors.append(f"Missing or duplicate ID {ident!r}")
        ids.add(ident)
        name = row["当前名称或替代接口"]
        path = row["当前文件"]
        if not name or not row["处理状态"]:
            errors.append(f"{ident} needs an action and a destination")
        if row["原文件"]:
            scope.add(row["原文件"])
        if not path:
            retired.add(row["评估时名称"])
            continue
        scope.add(path)
        if name in expected:
            errors.append(f"{ident} repeats {name}")
        expected[name] = path
    for row in rows:
        target = row["当前名称或替代接口"]
        if target and target in retired and target not in expected:
            errors.append(f"{row['编号']} points to retired name {target}")
    found = {}
    sources = {}
    for name, path, line in entries:
        if path not in scope:
            continue
        if path not in sources:
            sources[path] = (ROOT / path).read_text(encoding="utf-8").splitlines()
        if sources[path][line - 1].lstrip().startswith(("local notation ", "local infix")):
            continue
        found[name] = path
    for name, path in expected.items():
        if found.get(name) != path:
            errors.append(f"{name} expected in {path}, found in {found.get(name)}")
    for name in sorted(found.keys() - expected.keys()):
        reason = "Retired name still present" if name in retired else "Unlisted declaration"
        errors.append(f"{reason} in {found[name]} · {name}")
    return errors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh-cox", action="store_true",
                        help="Update the Cox dependency column from the compiled main proofs.")
    args = parser.parse_args()
    with LEDGER.open(encoding="utf-8-sig", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    errors = check(rows, inventory())
    if errors:
        sys.exit("\n".join(errors))
    if args.refresh_cox:
        uses = cox_dependencies()
        for row in rows:
            name = row["当前名称或替代接口"]
            row["Cox 11.1"] = " ".join(uses.get(name, ["—"])) if row["当前文件"] else "不适用"
        output = io.StringIO()
        writer = csv.DictWriter(output, fieldnames=rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
        LEDGER.write_text(output.getvalue(), encoding="utf-8")
    active = sum(bool(row["当前文件"]) for row in rows)
    print(f"{len(rows)} records checked, {active} current declarations in the reviewed modules.")
