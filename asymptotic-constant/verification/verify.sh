#!/bin/sh
# Replay the current manuscript certificates and the Lean source-level audit.
set -eu
verification_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
if [ "$#" -eq 1 ] && [ "$1" = "--journal" ]; then
    python3 -I -S -B "$verification_dir/verify_numerics.py" --kernel-replay
    python3 -B "$verification_dir/check_fixed_cycle_histograms.py" --all
    python3 -I -S -B "$verification_dir/verify_fixed_majorants.py"
    python3 -I -S -B "$verification_dir/verify_two_gap_fans.py"
    python3 -B "$verification_dir/check_catalogue_reserves.py"
else
    python3 -I -S -B "$verification_dir/verify_numerics.py" "$@"
fi
cd "$verification_dir/../lean"
exec lake env python3 ../verification/check_lean.py
