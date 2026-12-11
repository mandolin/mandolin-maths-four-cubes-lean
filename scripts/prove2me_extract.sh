#!/usr/bin/env bash
# Read-only extraction of the original FourCubes proof development.
# No Prove2Me credentials, network writes, or publication operations.
set -euo pipefail
cd "$(dirname "$0")/.."
PIN=654c1e2b3b4821971a741781142a89a53731413a
TOOLS_PIN=dfbaf3535e0970a4fef6a3cc3512b9d8dc13919a
MATHLIB_PIN=c5ea00351c28e24afc9f0f84379aa41082b1188f
TOOLS="$PWD/.prove2me-tools"
OUT="$PWD/.prove2me-report"
mkdir -p "$OUT/sketch" "$OUT/runner"
git diff --exit-code "$PIN" HEAD -- FourCubes.lean FourCubes lakefile.toml lake-manifest.json lean-toolchain
test "$(git -C "$TOOLS" rev-parse HEAD)" = "$TOOLS_PIN"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.30.0'
python3 - "$MATHLIB_PIN" <<'PY'
import json, sys
p = next(p for p in json.load(open("lake-manifest.json"))["packages"] if p["name"] == "mathlib")
assert p["rev"] == sys.argv[1], p
PY
printf '%s\n' "$PIN" > "$OUT/source-commit.txt"
printf '%s\n' "$TOOLS_PIN" > "$OUT/extractor-commit.txt"
lean --version | tee "$OUT/lean-version.txt"
lake exe cache get Mathlib.Algebra.MvPolynomial.Eval Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.Int.ModEq Mathlib.Data.Nat.Prime.Int Mathlib.RingTheory.Coprime.Lemmas Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith
lake build FourCubes
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB_PIN"
cat > "$OUT/runner/Audit.lean" <<'LEAN'
import FourCubes
#print axioms FourCubes.formula_cubeSum
#print axioms FourCubes.ordered_four_cube_equation
#check FourCubes.formula_cubeSum
#check FourCubes.ordered_four_cube_equation
LEAN
lake env lean "$OUT/runner/Audit.lean" | tee "$OUT/axioms-and-types.txt"
python3 - "$OUT/axioms-and-types.txt" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("FourCubes.formula_cubeSum", "FourCubes.ordered_four_cube_equation"):
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    if not m:
        assert ("'" + name + "' does not depend on any axioms") in text, name
        continue
    axioms = {x.strip() for x in m.group(1).split(",") if x.strip()}
    assert axioms <= allowed, (name, axioms - allowed)
PY
# Use the platform's exact pinned extraction scripts, changing only the two
# explicitly documented project-selection lines.
python3 - "$TOOLS" "$OUT" <<'PY'
import pathlib, sys
tools, out = map(pathlib.Path, sys.argv[1:])
s = (tools / "scripts/extract_decl_graph.lean").read_text()
assert s.count("import SumSquares\n") == 1
assert s.count("let projPrefix := `SumSquares") == 1
s = s.replace("import SumSquares\n", "import FourCubes\n", 1)
s = s.replace("let projPrefix := `SumSquares", "let projPrefix := `FourCubes", 1)
(out / "runner/extract_decl_graph.lean").write_text(s)
(out / "runner/extract_sketch_info.lean").write_bytes((tools / "scripts/extract_sketch_info.lean").read_bytes())
PY
lake env lean "$OUT/runner/extract_decl_graph.lean"
mv decl_graph.jsonl "$OUT/decl_graph.jsonl"
for f in FourCubes.lean FourCubes/*.lean; do
  slug="${f//\//_}"
  echo "Extracting source positions: $f"
  lake env lean --run "$OUT/runner/extract_sketch_info.lean" "$f" FourCubes > "$OUT/sketch/${slug%.lean}.jsonl"
done
python3 - "$OUT" <<'PY'
import collections, json, pathlib, sys
p = pathlib.Path(sys.argv[1])
rows = [json.loads(l) for l in (p/"decl_graph.jsonl").read_text().splitlines() if l.strip()]
by_name = {d["name"]: d for d in rows}
targets = ["FourCubes.formula_cubeSum", "FourCubes.ordered_four_cube_equation"]
for t in targets:
    assert t in by_name and by_name[t]["kind"] == "theorem" and by_name[t]["startLine"] > 0, t
    assert by_name[t]["valueDeps"], t
# Inventory, not a final upload decomposition: keep compiler-generated
# constants in the graph until reachability is computed.
roots = targets + [d["name"] for d in rows if d["isInstance"]]
reachable, stack = set(), list(roots)
while stack:
    n = stack.pop()
    if n in reachable or n not in by_name:
        continue
    reachable.add(n)
    d = by_name[n]
    stack.extend(d["typeDeps"] + d["valueDeps"])
    if d["kind"] == "inductive":
        stack.extend(x["name"] for x in rows if x["kind"] == "ctor" and x["name"].startswith(n + "."))
source = [by_name[n] for n in reachable if by_name[n]["startLine"] > 0]
sketch_counts = {}
for f in sorted((p/"sketch").glob("*.jsonl")):
    facts = [json.loads(l) for l in f.read_text().splitlines() if l.strip()]
    sketch_counts[f.name] = dict(collections.Counter(d["kind"] for d in facts))
summary = {
    "targets": targets,
    "all_declarations": len(rows),
    "reachable_declarations_including_generated": len(reachable),
    "reachable_declarations_with_source_span": len(source),
    "reachable_by_module": dict(sorted(collections.Counter(d["module"] for d in source).items())),
    "reachable_by_kind": dict(sorted(collections.Counter(d["kind"] for d in source).items())),
    "sketch_counts": sketch_counts,
    "status": "extraction-only; no platform records created"
}
(p/"summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
PY
git diff --exit-code "$PIN" HEAD -- FourCubes.lean FourCubes lakefile.toml lake-manifest.json lean-toolchain
