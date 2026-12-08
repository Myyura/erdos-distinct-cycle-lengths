"""Bind the native fixed-law quadratic maxima to the coarse register and the fine residual mesh."""

import argparse
from bisect import bisect_right
from fractions import Fraction
from hashlib import sha256
from math import floor
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

from generate_k14_fixed_events import native_inputs, tables, module, joined, referee_modules
from generate_residual_packing import ARCHIVE, DIGEST, OUT, pieces


def generate(laws, knots, fine_spans):
    _, grid = tables(laws, knots)
    scale = 10**30
    stretch = Fraction(33323, 50000)
    upper = [0] * 15365
    for (a, b), (_, _, _, c0, c1, c2) in zip(zip(knots, knots[1:]), grid):
        points = [a, b]
        if c2 < 0:
            vertex = Fraction(-c1, 2*c2)
            if a < vertex < b:
                points.append(vertex)
        high = max(c0 + x*(c1 + x*c2) for x in points)
        units = 10**23 - floor(10**18 * (1-high/10**22)) * 10**5
        cell = floor(320*a)
        upper[cell] = max(upper[cell], units)
    lines = []
    for start in range(0, len(upper), 256):
        lines.append(f"def capPage{start//256} : Array Nat := #[" +
                     ",".join(map(str, upper[start:start+256])) + "]")
    lines.extend(["def capPages := #[" +
                  ",".join(f"capPage{j}" for j in range(61)) + "]",
                  "def capLookup (i : Nat) : Nat := (((capPages[i/256]?).getD #[])[i%256]?).getD 0"])
    yield "V2K14FixCaps", module(["V2K14FixedRawControls"], lines)
    bindings = []
    for j in range(61):
        end = min(256*(j+1),15365)
        name = f"V2K14FixCapRegister{j:02}"; bindings.append(name)
        deps = ["V2K14FixCaps","V2K14FixedRegisterScan",f"V2K14LedgerCells{j:02}"]
        body = [f"def readCapPage{j} (i : Nat) : Nat := (capPage{j}[i%256]?).getD 0",""]
        start=256*j
        for k in range(0,end-start,16):
            count=min(16,end-start-k)
            body.extend([f"private theorem subCap{j}_{k} : readsCaps readCapPage{j} {start+k} ((cells{j}.drop {k}).take {count}) = some {start+k+count} :=",
                         "  by decide +kernel"])
        body.extend([f"theorem registeredCap{j} : readsCaps capLookup {start} cells{j} = some {end} := by",
                     f"  apply reads_congr readCapPage{j} capLookup",
                     "  · intro i lo hi",
                     f"    have len : cells{j}.length={end-start} := by decide +kernel",
                     "    rw [len] at hi",
                     f"    have page : i/256={j} := by omega",
                     "    unfold capLookup", "    rw [page]", "    rfl",
                     f"  · change readsCaps readCapPage{j} {start} (cells{j}.drop 0) = some {end}"])
        for k in range(0,end-start,16):
            count=min(16,end-start-k)
            body.append(f"    apply reads_split _ _ _ _ {k} {count} _ subCap{j}_{k}")
        body.append("    decide +kernel")
        yield name, module(deps, body)
    body = ["open scoped ENNReal", "",
            "theorem registerChecked : readsCaps capLookup 0 cells = some 15365 := by",
            "  unfold cells",
            *[f"  apply reads_append _ _ _ _ _ _ _ registeredCap{j}" for j in reversed(range(1,61))],
            "  exact registeredCap0", "",
            "theorem capCharge (i : CellIndex) :",
            "    fixedCharge i = ENNReal.ofReal ((capLookup i.val : ℝ)/(10^23:ℝ)) := by",
            "  have hi : i.val < cells.length := by rw [cell_count]; exact i.isLt",
            "  have eq := reads_entry capLookup 0 15365 i.val 0 cells registerChecked hi",
            "  simp only [Nat.zero_add] at eq",
            "  have castEq := congrArg (fun z : Int => ENNReal.ofReal ((z:ℝ)/(10^23:ℝ))) eq.symm",
            "  simpa only [fixedCharge,Ledger.scale,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using castEq"]
    yield "V2K14FixedCapCharge", module(["V2K14FixedRegister",*bindings], body)
    sign_checks = []; sign_deps = []
    count = sum(map(len,laws))
    for start in range(0, count, 1024):
        end = min(start+1024,count); k=start//1024
        name=f"V2K14FixPos{k:03}"; sign_deps.append(name)
        local=[]; body=[]
        for x in range(start,end,32):
            stop=min(end,x+32); label=f"signRange{x}"; local.append(label)
            body.extend([f"private theorem {label} : Checked (pieceOK sweep) {x} {stop} :=",
                         f"  checked_range _ {x} {stop-x} (by decide +kernel)"])
        label=f"signBlock{k}"; sign_checks.append(label)
        body.extend([f"theorem {label} : Checked (pieceOK sweep) {start} {end} :=", "  "+joined(local)])
        yield name, module(["V2K14FixRaw","V2K14FixedPieceTest"],body)
    yield "V2K14FixedAllSigns", module(sign_deps, [
        "theorem native_signs (i : Nat) (hi : i<100181) : pieceOK sweep i :=",
        "  "+joined(sign_checks)+" i (Nat.zero_le _) hi"])
    checks = []; deps = []
    for start in range(0, len(knots)-1, 1024):
        end = min(start+1024, len(knots)-1); k = start//1024
        name = f"V2K14FixMaximum{k:02}"; deps.append(name)
        local = []; body = []
        for x in range(start,end,32):
            stop = min(end,x+32); tag = f"maximumRange{x}"; local.append(tag)
            body.extend([f"private theorem {tag} : Checked (rawOK sweep capLookup) {x} {stop} :=",
                         f"  checked_range _ {x} {stop-x} (by decide +kernel)"])
        tag = f"maximum{k}"; checks.append(tag)
        body.extend([f"theorem {tag} : Checked (rawOK sweep capLookup) {start} {end} :=",
                    "  " + joined(local)])
        yield name, module(["V2K14FixRaw","V2K14FixCaps"], body)
    yield "V2K14FixedAllMaxima", module(deps, [
        "theorem native_maxima (j : Nat) (h : j<49051) : rawOK sweep capLookup j :=",
        "  " + joined(checks) + " j (Nat.zero_le _) h"])
    deps = []; splits = []
    for start in range(0,len(fine_spans),512):
        j = start//512; name = f"V2K14FixLinks{j:02}"; deps.append(name)
        ids = []
        for lo,hi in fine_spans[start:start+512]:
            x = Fraction(lo,scale)/stretch; y = Fraction(hi,scale)/stretch
            n = bisect_right(knots, x)-1
            assert knots[n] <= x < y <= knots[n+1], (n, x, y)
            ids.append(n)
        splits.append(f"links{j}")
        body = [f"def nativeIndices{j} : List Nat := [" + ",".join(map(str,ids)) + "]",
                f"def links{j} := bound{j}.zip nativeIndices{j}",
                f"theorem layoutLinks{j} : links{j}.map Prod.fst = bound{j} := List.map_fst_zip (by decide +kernel)",
                f"theorem checksLinks{j} : links{j}.all (fun p => linked sweep p.1.1 p.1.2 p.2) = true := by decide +kernel"]
        yield name, module(["V2K14FixRaw","V2K14FixedRawControls",f"V2K14FixedFine{j:02}"],body)
    body = ["def allLinks := " + " ++ ".join(splits),
            "theorem linked_fine : ∀ p∈fineCatalogue, ∃ j, linked sweep p.1 p.2 j := by",
            "  have layout : allLinks.map Prod.fst = fineCatalogue := by",
            "    simp only [fineCatalogue,allLinks,List.map_append," + ",".join(f"layoutLinks{j}" for j in range(len(splits))) + "]",
            "  have ok : allLinks.all (fun p => linked sweep p.1.1 p.1.2 p.2) = true := by",
            "    simp [allLinks," + ",".join(f"checksLinks{j}" for j in range(len(splits))) + "]",
            "  intro p hp", "  rw [← layout] at hp",
            "  obtain ⟨⟨q,j⟩,h,rfl⟩ := List.mem_map.mp hp",
            "  exact ⟨j,List.all_eq_true.mp ok _ h⟩"]
    yield "V2K14FixedMeshLinks", module(["V2K14FixedFineCatalogue",*deps],body)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--referee-only",action="store_true",help="check only modules in the published fixed-layer entry point")
    args=parser.parse_args()
    target = referee_modules() if args.referee_only else None
    if sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Unrecognized packing archive")
    with tempfile.TemporaryDirectory() as tmp:
        with ZipFile(ARCHIVE) as z:
            z.extractall(tmp)
        sys.path.insert(0,str(Path(tmp)/"packing-certificate"))
        import fixed, moving
        laws, knots = native_inputs(fixed)
        spans = [(r[0],r[1]) for r in pieces(fixed,moving)]
    for name, value in generate(laws,knots,spans):
        if target is not None and name not in target:
            continue
        dest=OUT/(name+".lean")
        if args.check:
            if dest.read_text()!=value:
                raise SystemExit(f"Native mesh mismatch: {dest}")
        else:
            dest.write_text(value)


if __name__ == "__main__":
    main()
