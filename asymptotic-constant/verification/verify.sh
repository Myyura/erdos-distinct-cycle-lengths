#!/bin/sh
# Replay the current manuscript certificates and the Lean source-level audit.
set -eu
verification_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
python3 -I -S -B "$verification_dir/verify_numerics.py" "$@"
cd "$verification_dir/../lean"
exec lake env python3 ../verification/check_lean.py
