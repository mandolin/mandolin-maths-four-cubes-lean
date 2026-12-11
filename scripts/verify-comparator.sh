#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for cmd in bwrap lake lean python3; do
  command -v "$cmd" >/dev/null || { echo "Missing required command: $cmd" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "Missing toolchain binary: $tool" >&2; exit 1; }
done
config=$(mktemp "${TMPDIR:-/tmp}/four-cubes-comparator.XXXXXX.json")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json, pathlib, sys
source, dest, prefix = sys.argv[1:]
cfg = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
if "external_kernels" in cfg:
    raise SystemExit("Do not add external_kernels to submitted comparator.json")
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {"nanoda": [prefix+"/bin/nanoda_bin"], "con-ron": [prefix+"/bin/con-ron"]}
pathlib.Path(dest).write_text(json.dumps(cfg, indent=2)+"\n", encoding="utf-8")
PY
lake exe cache get
lake comparator --config "$config"
