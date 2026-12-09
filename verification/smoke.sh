#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -f "$work/certify" "$work/verify"; rmdir "$work"' EXIT
compiler="${CXX:-c++}"
"$compiler" -std=c++20 -O2 verification/certify.cpp -o "$work/certify"
"$compiler" -std=c++20 -O2 verification/verify.cpp -o "$work/verify"
python3 verification/regression.py "$work/certify" "$work/verify" certificates/palette.txt
