"""Compare all 15,365 original cell registers with exact digits of a common integer."""

import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction
from zipfile import ZipFile

from generate_k14_moving_histogram import ENTRY, HERE, SHA256, verifier

NS = "DistinctCycleLengths.V2K14.Ledger.MovingHistogram"
NCELLS = 15365


def generate(path):
    with ZipFile(path) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected certificate rows")
    events = Counter()
    for mass, kind, graph in json.loads(raw):
        m = Fraction(mass)
        _, _, counts = {"g":verifier.graph, "t":verifier.tetr}[kind](graph)
        for (a,b), copies in counts.items():
            den = m.denominator * 33323 * (b-a)
            u = (10**23*16000000*m.numerator*copies + den-1)//den
            events[a]+=u
            events[b]-=u
    levels = [0]
    for i in range(NCELLS):
        levels.append(levels[-1]+events[i])
    word = 0
    for charge in reversed(levels[1:]):
        if not 0 <= charge < 2**96:
            raise ValueError("Unexpected register digit")
        word = (word << 96) + charge
    chunks = []
    while word:
        chunks.append(hex(word % 2**2048))
        word >>= 2048
    target = ["module", "public import DistinctCycleLengths.V2K14MovingDigitScan", "",
              "/-! Integer specified by its little-endian, 2,048-bit limbs. -/",
              "@[expose] public section", f"namespace {NS}", "",
              "def occupation : Nat := readWord [", ",\n".join(chunks)+"]", "",
              f"end {NS}", ""]
    yield "V2K14MovingOccupationTarget", "\n".join(target)
    starts = list(range(0,NCELLS,256))
    blocks = []
    for first in range(0,len(starts),6):
        ids = list(range(first,min(first+6,len(starts))))
        imports = ["public import DistinctCycleLengths.V2K14MovingOccupationTarget",
                   *[f"public import DistinctCycleLengths.V2K14LedgerCells{i:02}" for i in ids],
                   "public import Mathlib.Tactic.Eval"]
        name = f"V2K14MovingDigits{first//6:02}"
        body = ["module", *imports, "", "/-! Direct comparison with original register transitions. -/",
                "@[expose] public section", f"namespace {NS}", "", "set_option maxRecDepth 30000",
                "set_option maxHeartbeats 0", ""]
        for i in ids:
            start=starts[i]
            end=min(start+256,NCELLS)
            before=f"(occupation >>> {96*start})" if start else "occupation"
            after=f"(occupation >>> {96*end})" if end<NCELLS else "0"
            body += [f"theorem digits{i:02} : scanDigits {before} {levels[start]} cells{i} =",
                     f"    some ({after},{levels[end]}) := by decide +kernel", ""]
        body += [f"end {NS}", ""]
        blocks.append(name)
        yield name, "\n".join(body)
    body = ["module", "public import DistinctCycleLengths.V2K14MovingOccupation",
            "public import DistinctCycleLengths.CurrentPhysicalCells",
            *["public import DistinctCycleLengths."+n for n in blocks], "",
            "@[expose] public section", f"namespace {NS}", "",
            "set_option maxRecDepth 12000", "", "theorem digitsChecked : scanDigits occupation 0 cells = some (0,0) := by",
            "  unfold cells", *[f"  apply digitScan_append _ _ _ _ _ _ _ _ _ digits{i:02}" for i in reversed(range(1,len(starts)))],
            "  exact digits00", "",
            "private theorem scan_reads {w v : Nat} {x y : Int} {cs : List (Int × Int)}",
            "    (h : scanDigits w x cs = some (v,y)) {i : Nat} (hi : i < cs.length) :",
            "    (layerEntries x cs i).2 = (digit w i : Int) := by",
            "  induction cs generalizing w x i with",
            "  | nil => simp at hi",
            "  | cons p cs ih =>",
            "    obtain ⟨d,c⟩ := p", "    simp only [scanDigits] at h", "    split at h <;> rename_i eqn",
            "    · cases i with", "      | zero => simpa [layerEntries,digit] using eqn",
            "      | succ i =>", "        have mem : i < cs.length := by simpa using hi",
            "        change (layerEntries (x+d) cs i).2 = _", "        rw [ih h mem]",
            "        simp only [digit,Nat.div_div_eq_div_mul,pow_succ']",
            "    · contradiction", "",
            "theorem registered_digit (i : CellIndex) :",
            "    (digit occupation i.val : Int) = (layerEntries 0 cells i.val).2 := by",
            "  have mem : i.val < cells.length := by rw [cell_count]; exact i.isLt",
            "  exact (scan_reads digitsChecked mem).symm", "",
            "theorem registered_load (i : CellIndex) :",
            "    (blockLoad nativeRows i.val : Int) = (layerEntries 0 cells i.val).2 := by",
            "  have mem : i.val < cells.length := by rw [cell_count]; exact i.isLt",
            "  rw [← occupation_digit _ i.isLt,scan_reads digitsChecked mem]", "",
            f"end {NS}", ""]
    yield "V2K14MovingRegisteredLoad", "\n".join(body)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive")
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    for name,body in generate(a.archive):
        dest=HERE/(name+".lean")
        if a.check:
            if dest.read_text()!=body:
                raise SystemExit(f"Reproducibility mismatch: {dest}")
        else:
            dest.write_text(body)


if __name__ == "__main__":
    main()
