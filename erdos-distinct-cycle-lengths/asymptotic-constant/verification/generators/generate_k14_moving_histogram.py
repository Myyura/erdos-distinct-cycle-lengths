"""Regenerate source-indexed interval multiplicities for the 3,150 moving laws."""

import argparse
import hashlib
import importlib.util
import json
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from generate_k14_moving_affine import ENTRY, HERE, SHA256

PREFIX = "V2K14MovingHistogram"
SHARD_SIZE = 128
GROUPS_PER_WORD = 16
spec = importlib.util.spec_from_file_location(
    "moving_verifier", Path(__file__).resolve().parents[1] / "certificates/packing/moving.py")
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)


def pack(groups):
    words = []
    for offset in range(0, len(groups), GROUPS_PER_WORD):
        word = 0
        for (lo, hi), copies in reversed(groups[offset:offset + GROUPS_PER_WORD]):
            if not (0 <= lo < hi < 16384 and 0 < copies < 4096):
                raise ValueError(f"Out-of-range histogram entry: {(lo, hi, copies)}")
            word = (word << 40) + (copies << 28) + (hi << 14) + lo
        words.append(str(word))
    return "[" + ",".join(words) + "]"


def generate(archive):
    with ZipFile(archive) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected source rows")
    rows = []
    roles = groups = 0
    for mass, kind, graph in json.loads(raw):
        _, _, counts = {"g": verifier.graph, "t": verifier.tetr}[kind](graph)
        groups += len(counts)
        roles += sum(counts.values())
        m = Fraction(mass)
        rows.append(f"⟨{m.numerator},{m.denominator},{pack(sorted(counts.items()))}⟩")
    if (len(rows), groups, roles) != (3150, 248548, 937833):
        raise ValueError("Unexpected source census")
    chunks = []
    namespace = "DistinctCycleLengths.V2K14.Ledger.MovingHistogram"
    for start in range(0, len(rows), SHARD_SIZE):
        number = start // SHARD_SIZE
        name = f"{PREFIX}{number:02}"
        chunks.append(name)
        body = ["module", "public import DistinctCycleLengths.V2K14MovingHistogramCore",
                "", "/-! Source-indexed moving histograms, in lexicographic endpoint order. -/",
                "@[expose] public section", f"namespace {namespace}", "",
                "set_option maxHeartbeats 0", ""]
        names = []
        for offset in range(start, min(start + SHARD_SIZE, len(rows)), 4):
            part = f"block{number:02}Rows{offset - start:03}"
            names.append(part)
            body += ["set_option maxRecDepth 30000 in", f"def {part} : List PackedRow := [",
                     ",\n".join(rows[offset:offset + 4]) + "]", ""]
        body += [f"def block{number:02} := " + " ++ ".join(names), "", f"end {namespace}", ""]
        yield name, "\n".join(body)
    body = ["module", *["public import DistinctCycleLengths." + n for n in chunks],
            "", "/-! Sorted slot histograms with native mass for all 3,150 moving laws. -/",
            "@[expose] public section", f"namespace {namespace}", "",
            "def rawLookup (sourceIndex : Nat) : PackedRow :=",
            "  let xs := match sourceIndex / 128 with",
            *[f"    | {j} => block{j:02}" for j in range(len(chunks))],
            "    | _ => []", "  (xs[sourceIndex % 128]?).getD default", "",
            "def lookup (sourceIndex : Nat) : List SlotGroup := (rawLookup sourceIndex).groups",
            "", f"end {namespace}", ""]
    yield PREFIX, "\n".join(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, body in generate(args.archive):
        path = HERE / (name + ".lean")
        if args.check:
            if path.read_text() != body:
                raise SystemExit(f"Reproducibility mismatch: {path}")
        else:
            path.write_text(body)


if __name__ == "__main__":
    main()
