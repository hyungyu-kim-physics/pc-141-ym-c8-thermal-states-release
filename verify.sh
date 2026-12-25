#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
if find submission -name '*.olean' -print -quit | grep -q .; then echo "Use a clean extraction"; exit 1; fi
export LEAN_PATH="${LEAN_PATH:?provide absolute Mathlib 4.20 paths}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
# Validate all original paths before building in the isolated copy.
cp -R . "$work/full"
cd "$work/full"
bash reproduce.sh
cd submission/lean
export LEAN_PATH=".:$LEAN_PATH"
python3 -I ../../audit/window.py
echo "RC4 verification PASS"
