"""Verify the finite two-gap case of the irreducible-kernel induction."""

import argparse
from collections import Counter
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile


# These are the five original inputs of the finite physical-cycle verifier.
FINITE = "high_q2_short/verify_high_q2_finite.py"
INPUTS = {
    FINITE: "5ec8b2c28206c1a18de1cc3e460f8b1f6b9265acc016c26b82792645e6e6858c",
    "zero_gap.py": "52adf7584307c6bf5828ad02444f91fad8b5ec5a141f8db78bcb4b581e667cdb",
    "verify_zero_gap.py": "73c7dd4017ca2dca0219fa552fd3ba3fd642d7b0f1fa241e9890d515472be0ba",
    "short_gap.py": "6dc0498462481700f0d6ada93cf6ed10441b10b71f103f1dc7283db2709974b0",
    "zero_gap_exact_weights.json": "de502ad42ebd223e3218a8ecfe9ab2d0ba534060ec55a091a15b1d0fe1999c29",
}


def extract_inputs(certificate, destination):
    with ZipFile(certificate) as outer:
        replay = outer.read("two-state-certificate/kernel-replay.pyz")
    with ZipFile(io.BytesIO(replay)) as archive:
        for name, digest in INPUTS.items():
            data = archive.read("raw/" + digest)
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Incorrect digest for {name}")
            path = destination / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(data)


def check_short_range(program):
    result = subprocess.run(
        [sys.executable, "-I", "-S", "-B", str(program)], check=True,
        capture_output=True, text=True,
    )
    rows = json.loads(result.stdout)["directed_exact_results"].values()
    proposals = sum(row["attempted"] for row in rows)
    accepted = sum(row["accepted"] for row in rows)
    minimum = min(row["minimum_directed_margin_1e15"][0] for row in rows)
    assert (proposals, accepted, minimum) == (3938, 2634, 32533578794561)
    return proposals, accepted, minimum


def check_remaining_zero_gaps(checker):
    recipes = json.loads(checker.PM.read_text())
    proposals = 0
    accepted = Counter()
    margins = []
    for chart, core, left, right in checker.templates():
        name = checker.shapedkey(chart)
        if name[:2] != "KK":
            continue
        plans = None
        for length in range(21, 24):
            rank = checker.rank(core) + 1 + length
            if not 17 <= rank <= 29:
                continue
            proposals += 1
            graph = checker.expand(core, left, right, length)
            assert checker.rank(graph) == rank
            if not checker.isprime(graph):
                continue
            if plans is None:
                plans = checker.pack_one(core, (left, right), name, recipes)
            surplus, _, weights, denominator = checker.finite_source(core, (length,), plans, rank)
            checker.check_reconstructed(graph, core, (length,), weights, denominator)
            scaled = surplus * checker.PREC
            margins.append(scaled.numerator // scaled.denominator)
            accepted[name[2]] += 1
    assert checker.PREC == 10**15
    assert (proposals, accepted["E"], accepted["J"]) == (29, 4, 12)
    assert min(margins) == 40280945781917
    return proposals, sum(accepted.values()), min(margins)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve().parent
    inputs = here / "inputs" if (here / "inputs").is_dir() else here
    parser.add_argument("certificate", type=Path, nargs="?",
                        default=inputs / "two-state-certificate.zip")
    parser.add_argument("--long-only", action="store_true",
                        help="Check only the 29 additional zero-gap proposals.")
    args = parser.parse_args()
    if sys.flags.optimize:
        parser.error("Assertions are required. Run Python without -O.")
    with tempfile.TemporaryDirectory(prefix="two-gap-fans-") as folder:
        work = Path(folder)
        extract_inputs(args.certificate, work)
        program = work / FINITE
        if not args.long_only:
            short = check_short_range(program)
        module = importlib.util.spec_from_file_location("finite_fans", program)
        checker = importlib.util.module_from_spec(module)
        module.loader.exec_module(checker)
        long = check_remaining_zero_gaps(checker)
    print("Long zero gaps: %d proposals, %d prime charts, surplus >= %d/10^15." % long)
    if not args.long_only:
        print("All two-gap fans: %d proposals, %d prime charts, surplus >= %d/10^15."
              % (short[0] + long[0], short[1] + long[1], min(short[2], long[2])))


if __name__ == "__main__":
    main()
