#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
[[ $(uname -s) == Linux ]] || { echo 'Use the designated Linux build environment.' >&2; exit 2; }
export PATH="/opt/palomar/bin:$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset LEAN_PATH LEAN_SRC_PATH
root=$(pwd -P)
kernel=/opt/palomar/bin/con-ron
[[ -x "$kernel" ]] || { echo 'Missing Palomar con-ron' >&2; exit 2; }
mkdir -p .lake/audit
out=$(mktemp -d "$root/.lake/audit/export.XXXXXXXX")
config="$out/comparator.json"
echo "Export directory: $out"
python3 -B scripts/export.py "$out"
trap 'unlink "$config"' EXIT
python3 -B - "$config" "$kernel" <<'PY'
from pathlib import Path
import hashlib
import json
import sys
sys.path.insert(0, "scripts")
from check import AX, TARGETS, load_json

cfg = load_json("comparator.json")
if cfg != dict(challenge_module="Challenge", solution_module="Solution",
               theorem_names=TARGETS, permitted_axioms=AX):
    raise SystemExit("Unexpected submitted configuration")
kernel = Path(sys.argv[2]).resolve(strict=True)
digest = hashlib.sha256(kernel.read_bytes()).hexdigest()
if digest != "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de":
    raise SystemExit("Invalid Palomar checker revision")
print("con-ron sha256", digest)
cfg["external_kernels"] = {"con-ron": [str(kernel), "--jobs=2", "--verified"]}
print("Temporary comparator settings", json.dumps(cfg, ensure_ascii=False))
Path(sys.argv[1]).write_text(json.dumps(cfg, indent=2), encoding="utf-8")
PY
unset COMPARATOR_BWRAP
lake comparator --config "$config" \
  --challenge-from-export "$out/Challenge.export" --solution-from-export "$out/Solution.export"
(cd "$out" && sha256sum --strict --check exports.sha256)
