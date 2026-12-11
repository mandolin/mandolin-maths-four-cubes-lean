#!/usr/bin/env bash
# Validate candidate payloads against stubs, then against proved children.
# No Prove2Me network writes.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT="$PWD/.prove2me-report"
STAGE="$OUT/staging"
if [[ "${PROVE2ME_REUSE_STAGE:-0}" == 1 ]]; then
  test -f "$STAGE/plan.json"
  test -d "$STAGE/platform"
  test -d "$STAGE/replay/Theorems"
  echo "Revalidating exact previously compiled platform payload in new toolchain"
else
  python3 scripts/prove2me_stage.py --facts "$OUT" --out "$STAGE" | tee "$OUT/stage-plan.txt"
fi
cp -a "$STAGE/platform/." .
cat >> lakefile.toml <<'TOML'

[[lean_lib]]
name = "Definitions"

[[lean_lib]]
name = "Theorems"

[[lean_lib]]
name = "Solutions"
TOML
mkdir -p "$OUT/validation" "$OUT/runner"
python3 - "$STAGE/plan.json" "$OUT" <<'PY'
import json, sys
from pathlib import Path
p=json.load(open(sys.argv[1]))
out=Path(sys.argv[2])
Path("Definitions.lean").write_text("\n".join("import "+x for x in p["definitions"])+"\n")
Path("Theorems.lean").write_text("\n".join("import "+n["statement_module"] for n in p["nodes"])+"\n")
for tag, module in [("original","FourCubes"),("staged","Theorems")]:
    lines = ["import "+module,"","set_option pp.fullNames true","set_option pp.universes true"]
    lines += ["#check "+n["name"] for n in p["nodes"]]
    (out/"runner"/("Types_"+tag+".lean")).write_text("\n".join(lines)+"\n")
for n in p["nodes"]:
    slug=n["name"].replace(".","_")
    code=f'''import {n["statement_module"]}
import {n["solution_module"]}
open Lean Meta in
run_meta do
  let t ← getConstInfo {chr(96)}{n["name"]}
  let s ← getConstInfo {chr(96)}solution
  unless (← isDefEq t.type s.type) do
    throwError "Solution and challenge types differ"
#print axioms solution
'''
    (out/"runner"/("Audit_"+slug+".lean")).write_text(code)
(out/"validation"/"node-order.txt").write_text("\n".join(n.replace(".","_") for n in p["upload_order"])+"\n")
PY
lake env lean "$OUT/runner/Types_original.lean" > "$OUT/validation/types-original.txt"
lake build Definitions Theorems
lake env lean "$OUT/runner/Types_staged.lean" > "$OUT/validation/types-staged.txt"
diff -u "$OUT/validation/types-original.txt" "$OUT/validation/types-staged.txt" | tee "$OUT/validation/type-diff.txt"
# The module named solution is private to each payload compilation. Audit
# each payload separately, importing its own statement only in the audit.
while IFS= read -r slug; do
  lake build "Solutions.Sol_$slug"
  lake env lean "$OUT/runner/Audit_$slug.lean" | tee "$OUT/validation/stub-$slug.txt"
done < "$OUT/validation/node-order.txt"
# Replay proved children in the same module paths, without changing the
# archived upload payloads.
cp -a "$STAGE/replay/Theorems/." Theorems/
lake build Theorems
while IFS= read -r slug; do
  lake build "Solutions.Sol_$slug"
  lake env lean "$OUT/runner/Audit_$slug.lean" | tee "$OUT/validation/proved-$slug.txt"
done < "$OUT/validation/node-order.txt"
python3 - "$OUT" <<'PY'
import json,pathlib,re,sys
p=pathlib.Path(sys.argv[1])
plan=json.loads((p/"staging/plan.json").read_text())
allowed={"propext","Classical.choice","Quot.sound"}
for n in plan["nodes"]:
    slug=n["name"].replace(".","_")
    s=(p/"validation"/("proved-"+slug+".txt")).read_text()
    m=re.search(r"'solution' depends on axioms:\s*\[([^\]]*)\]",s)
    if m:
        actual={x.strip() for x in m[1].split(",") if x.strip()}
        assert actual<=allowed,(slug,actual-allowed)
    else:
        assert "'solution' does not depend on any axioms" in s,(slug,s)
(p/"validation/PASS.json").write_text(json.dumps({
    "status":"passed","nodes":len(plan["nodes"]),
    "original_and_staged_type_printouts":"identical",
    "solution_vs_statement":"Lean definitional equality",
    "all_proved_replay":"built; allowed axioms only",
    "published":False},indent=2)+"\n")
PY
cat "$OUT/validation/PASS.json"
