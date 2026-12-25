#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
cd submission
python3 source_check.py
python3 adversarial.py
for f in arithmetic/*.py; do python3 "$f"; done
cd lean
if find . -name '*.olean' -print -quit | grep -q .; then
 echo "Use a fresh extraction without project oleans" >&2
 exit 1
fi
export LEAN_PATH=".:${LEAN_PATH:?provide the Lean 4.20 Mathlib search path}"
lean --version | grep 'version 4.20.0'
python3 build_ir.py
bash replay-ir.sh
python3 reject.py
lean ReviewIR.lean
lean -j2 -o Window.olean Window.lean
lean --run KernelIR.lean $(cat modules.txt) Window
