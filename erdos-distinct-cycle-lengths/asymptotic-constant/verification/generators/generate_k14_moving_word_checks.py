"""Regenerate kernel-checked additive occupation checks for the moving histograms."""

import argparse
import hashlib
import json
from zipfile import ZipFile

from generate_k14_moving_histogram import HERE, ENTRY, SHA256, SHARD_SIZE, verifier

PACKETS_PER_CHECK = 48
NAMESPACE = "DistinctCycleLengths.V2K14.Ledger.MovingHistogram"
PREFIX = "V2K14MovingWordCheck"


def modules(source):
    with ZipFile(source) as z:
        input_data = z.read(ENTRY)
    if hashlib.sha256(input_data).hexdigest() != SHA256:
        raise ValueError("Unexpected moving rows")
    counts = []
    for _, kind, edges in json.loads(input_data):
        _, _, groups = {"g": verifier.graph, "t": verifier.tetr}[kind](edges)
        counts.append((len(groups) + 15)//16)
    names = []
    for start in range(0, len(counts), SHARD_SIZE):
        ix = start//SHARD_SIZE
        number = f"{ix:02}"
        m = PREFIX + number
        names.append(m)
        body = ["module", "public import Mathlib.Tactic.Eval",
                "public import DistinctCycleLengths.V2K14MovingWord",
                "public meta import DistinctCycleLengths.V2K14MovingWord",
                "public meta import DistinctCycleLengths.V2K14MovingHistogram" + number,
                "public import DistinctCycleLengths.V2K14MovingHistogram" + number, "",
                "/-! The interpreter proposes compact integers. The kernel checks each one. -/",
                "@[expose] public section", f"namespace {NAMESPACE}.Check{number}", "",
                "set_option maxRecDepth 30000", "set_option maxHeartbeats 0", ""]
        parts = []
        for k in range(0, sum(counts[start:start+SHARD_SIZE]), PACKETS_PER_CHECK):
            j = k//PACKETS_PER_CHECK
            parts.append(j)
            body += [f"def p{j} := ((packets block{number}).drop {k}).take {PACKETS_PER_CHECK}",
                     f"def v{j} : Nat × Nat := eval% packetSum p{j}",
                     f"theorem c{j} : packetSum p{j} = v{j} := by decide +kernel", ""]
        listing = lambda key: "["+",".join(f"{key}{j}" for j in parts)+"]"
        partmod = PREFIX + "Parts" + number
        yield partmod, "\n".join(body + [f"end {NAMESPACE}.Check{number}", ""])
        body = ["module", "public import DistinctCycleLengths." + partmod,
                "public meta import DistinctCycleLengths." + partmod,
                "", "@[expose] public section", f"namespace {NAMESPACE}.Check{number}", "",
                "set_option maxRecDepth 30000", "set_option maxHeartbeats 0", ""]
        body += ["def pieces := " + listing("p"),
                 f"theorem layout : pieces.flatten = packets block{number} := by decide +kernel",
                 "def value : Nat × Nat := sumWords " + listing("v"),
                 "theorem exactSum : sumWords (pieces.map packetSum) = value := by",
                 "  change sumWords ["+",".join(f"packetSum p{j}" for j in parts)+"] = _",
                 "  simp only ["+",".join(f"c{j}"for j in parts)+"]", "  rfl", "",
                 *[f"private theorem localValid{j} : block{number}Rows{j:03}.all (admissibleRow 15365) = true := by decide +kernel"
                   for j in range(0, min(SHARD_SIZE,len(counts)-start),4)],
                 f"theorem valid : block{number}.all (admissibleRow 15365) = true := by",
                 f"  simp [block{number},"+",".join(f"localValid{j}" for j in range(0,min(SHARD_SIZE,len(counts)-start),4))+"]",
                 "", f"end {NAMESPACE}.Check{number}", ""]
        yield m, "\n".join(body)
    bs = [f"block{j:02}" for j in range(len(names))]
    vs = [f"Check{j:02}.value" for j in range(len(names))]
    body = ["module", "public import DistinctCycleLengths.V2K14MovingWordSound",
            "public import DistinctCycleLengths.V2K14MovingHistogram",
            "public import DistinctCycleLengths.V2K14MovingOccupationTarget",
            *["public import DistinctCycleLengths."+n for n in names], "",
            "/-! The complete rounded moving-layer census in the native source order. -/",
            "@[expose] public section", f"namespace {NAMESPACE}", "",
            "set_option maxRecDepth 10000", "set_option maxHeartbeats 0", ""]
    for j in range(len(names)):
        n = f"{j:02}"
        body += [f"private theorem checked{n} : blockWord block{n} = Check{n}.value := by",
                 f"  rw [block_as_packets, ← Check{n}.layout, packetSum_flatten, Check{n}.exactSum]", ""]
    body += ["def nativeRows : List PackedRow := " + " ++ ".join(bs),
             "def nativeValue : Nat × Nat := sumWords [" + ",".join(vs) + "]", "",
             "theorem nativeWord : blockWord nativeRows = nativeValue := by",
             "  simp only [nativeRows,blockWord_append," + ",".join(f"checked{j:02}" for j in range(len(bs)))+"]",
             "  decide +kernel", "",
             "theorem nativeValid : nativeRows.all (admissibleRow 15365) = true := by",
             "  simp [nativeRows,"+",".join(f"Check{j:02}.valid" for j in range(len(bs)))+"]", "",
             "theorem total_rounded_units : nativeValue.1 = 37508433901776373347511268 := by decide +kernel",
             "theorem occupation_eq : nativeValue.2 / (radix-1) = occupation := by decide +kernel", "",
             "theorem occupation_digit (i : Nat) (hi : i < 15365) : digit occupation i = blockLoad nativeRows i := by",
             "  have bound : (blockWord nativeRows).1 < radix := by rw [nativeWord,total_rounded_units]; decide",
             "  simpa only [nativeWord,occupation_eq] using block_digit nativeRows nativeValid bound i hi", "",
             f"end {NAMESPACE}", ""]
    yield "V2K14MovingOccupation", "\n".join(body)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive")
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    for name, s in modules(a.archive):
        path = HERE / (name+".lean")
        if a.check:
            if path.read_text() != s:
                raise SystemExit(f"Unexpected proof source {path}")
        else:
            path.write_text(s)


if __name__ == "__main__":
    main()
