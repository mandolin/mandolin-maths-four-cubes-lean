#!/usr/bin/env python3
"""Audit actual Lean reports, not merely textual absence of placeholders."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
THEOREMS = ("FourCubes.Palomar.formula_sound",
            "FourCubes.Palomar.complete_ordered_solution",
            "FourCubes.formula_cubeSum",
            "FourCubes.ordered_four_cube_equation")

def check_output(output):
    found = {}
    for name in THEOREMS:
        pattern = rf"'{re.escape(name)}'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, output))
        if len(matches) != 1:
            raise ValueError(f"Expected exactly one axiom report for {name}; got {len(matches)}")
        body = matches[0].group(1)
        axioms = {a.strip() for a in body.split(",") if a.strip()} if body else set()
        if axioms - ALLOWED:
            raise ValueError(f"Forbidden axioms for {name}: {sorted(axioms - ALLOWED)}")
        found[name] = sorted(axioms)
    return found

if __name__ == "__main__":
    proc = subprocess.run(["lake", "env", "lean", "AuditAxioms.lean"], cwd=ROOT,
                          text=True, encoding="utf-8", errors="replace",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="")
    if proc.returncode:
        sys.exit(proc.returncode)
    try:
        result = check_output(proc.stdout)
    except ValueError as exc:
        sys.exit(str(exc))
    for name, axioms in result.items():
        print(f"{name}: allowed axioms only: {axioms}")
