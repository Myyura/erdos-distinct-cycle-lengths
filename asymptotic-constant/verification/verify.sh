#!/bin/sh
# Replay the arithmetic certificate and the Lean source-level audit.
set -eu
verification_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
python3 "$verification_dir/../certificates/verify_certificate.py"
cd "$verification_dir/../lean"
exec lake env python3 ../verification/check_lean.py
