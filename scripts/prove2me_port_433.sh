#!/usr/bin/env bash
# Port the verified staging payload using guarded proof-only compatibility repairs.
# No Prove2Me credentials or upload operations.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT="$PWD/.prove2me-report"
mkdir -p "$OUT"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
python3 - validated.zip "$OUT" <<'PY'
import hashlib,json,pathlib,sys,zipfile
archive=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2])
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='179ffc458fedfe07dc2b3e17b56ebb4a8adcbeb653c911c866ff9525defac3d5'
with zipfile.ZipFile(archive) as z:
    assert json.loads(z.read('validation/PASS.json'))['status']=='passed'
    for p in z.namelist():
        if p.endswith('/') or not p.startswith('staging/'): continue
        assert '..' not in pathlib.PurePosixPath(p).parts
        target=out/p; target.parent.mkdir(parents=True,exist_ok=True); target.write_bytes(z.read(p))
    (out/'types-original-430.txt').write_bytes(z.read('validation/types-original.txt'))
    (out/'source-commit.txt').write_bytes(z.read('source-commit.txt'))
print('Exact validated 4.30 platform payload restored; fresh validation required.')
PY
python3 scripts/prove2me_repair_433.py "$OUT"
lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '0df444a360eaa60ab8c11dca51a86af692955474'
lean --version | tee "$OUT/lean-version.txt"
cp lake-manifest.json "$OUT/ported-lake-manifest.json"
cp lean-toolchain "$OUT/ported-lean-toolchain.txt"
lake exe cache get Mathlib.Algebra.MvPolynomial.Eval Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.Int.ModEq Mathlib.Data.Nat.Prime.Int Mathlib.RingTheory.Coprime.Lemmas Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith
lake build FourCubes
PROVE2ME_REUSE_STAGE=1 bash scripts/prove2me_validate.sh
diff -u "$OUT/types-original-430.txt" "$OUT/validation/types-original.txt" | tee "$OUT/validation/cross-version-type-diff.txt"
python3 - "$OUT" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); proof=json.loads((p/'validation/PASS.json').read_text())
assert proof['status']=='passed' and proof['nodes']==9
proof['mathlib_rev']='0df444a360eaa60ab8c11dca51a86af692955474'
proof['toolchain']='leanprover/lean4:v4.33.1'
proof['cross_version_type_printouts']='identical'
proof['previous_payload_sha256']='179ffc458fedfe07dc2b3e17b56ebb4a8adcbeb653c911c866ff9525defac3d5'
(p/'validation/PORT_PASS.json').write_text(json.dumps(proof,indent=2)+'\n')
print(json.dumps(proof,indent=2))
PY
