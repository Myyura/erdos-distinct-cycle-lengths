"""Bind every integral histogram to its physical affine or tetrahedral row."""

import argparse
import hashlib
import json
from zipfile import ZipFile
from generate_k14_moving_histogram import ENTRY, HERE, SHA256

NS="DistinctCycleLengths.V2K14.Ledger.MovingHistogram"


def modules(path):
    with ZipFile(path) as z:
        raw=z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest()!=SHA256:
        raise ValueError("Unexpected moving rows")
    data=json.loads(raw)
    affine=[i for i,(_,kind,_) in enumerate(data) if kind=="g"]
    tetra=[i for i,(_,kind,_) in enumerate(data) if kind=="t"]
    quote=lambda xs:"["+",".join(map(str,xs))+"]"
    tabs = [f"ids{j:02}" for j in range((len(affine)+127)//128)]
    head = ["module", "public import Init", "", "@[expose] public section", f"namespace {NS}", "",
            "set_option maxRecDepth 30000", "set_option maxHeartbeats 0", ""]
    for j,t in enumerate(tabs):
        head += [f"def {t} : List Nat := "+quote(affine[j*128:j*128+128])]
    head += ["def tetraIds : List Nat := "+quote(tetra),
             "def isAffine (i : Nat) : Bool := !("+str(sum(1<<i for i in tetra))+" : Nat).testBit i",
             "theorem split_affine : (List.range 3150).filter isAffine = "+" ++ ".join(tabs)+" := by decide +kernel",
             "theorem split_tetra : (List.range 3150).filter (fun i => !isAffine i) = tetraIds := by decide +kernel",
             "",f"end {NS}",""]
    yield "V2K14MovingSourceIndex","\n".join(head)
    shards=[]
    for start in range(0,len(affine),128):
        j=start//128
        nn=f"{j:02}"
        ref="V2K14Moving.V2K14MovingAffine"+nn
        name="V2K14MovingSource"+nn
        shards.append(name)
        ids=affine[start:start+128]
        body=["module","public import DistinctCycleLengths.V2K14MovingRoundedRows",
              "public import DistinctCycleLengths.V2K14MovingAffine"+nn,
              "public import DistinctCycleLengths.V2K14MovingSourceIndex","",
              "@[expose] public section",f"namespace {NS}", "open V2K14Fixed","",
              "set_option maxRecDepth 12000", "set_option maxHeartbeats 0","",
              f"theorem affIds{nn} : {ref}.rows.map AffineRow.sourceIndex = ids{nn} := by decide +kernel",
              f"theorem mass{nn} : {ref}.rows.all (fun r => decide (rowMass r = mass (rawLookup r.sourceIndex))) = true := by",
              "  decide +kernel","",f"end {NS}",""]
        yield name,"\n".join(body)
    ns=[f"{j:02}" for j in range(len(shards))]
    ks=[j*128 for j in range(25)]
    digest="V2K14MovingSourceOrder"
    body=["module","public import DistinctCycleLengths.V2K14MovingHistogram","",
          "@[expose] public section",f"namespace {NS}", "", "set_option maxRecDepth 30000",
          "set_option maxHeartbeats 0",""]
    ranges=[]
    for j,k in enumerate(ks):
        rg=f"List.range' {k} {min(128,len(data)-k)}"
        ranges.append("("+rg+")")
        body += [f"theorem lookupBlock{j:02} : ({rg}).map rawLookup = block{j:02} := by rfl",""]
    body += ["def catalogueRows := "+" ++ ".join(f"block{j:02}" for j in range(25)), "",
             "theorem indexRanges : List.range 3150 = "+" ++ ".join(ranges)+" := by decide +kernel",
             "",f"end {NS}",""]
    yield digest,"\n".join(body)
    body=["module", "public import DistinctCycleLengths.V2K14MovingHistogram",
          "public import DistinctCycleLengths."+digest,
          *["public import DistinctCycleLengths."+n for n in shards],"", "@[expose] public section",
          f"namespace {NS}", "open V2K14Fixed","", "set_option maxRecDepth 30000", "set_option maxHeartbeats 0","",
          "private theorem tetra_indices : Tetra.rows.map Tetra.Row.sourceIndex = tetraIds := by decide +kernel",
          "theorem catalogue_indices : ((V2K14Moving.rows.map AffineRow.sourceIndex) ++ (Tetra.rows.map Tetra.Row.sourceIndex)).Perm (List.range 3150) := by",
          "  simp only [V2K14Moving.rows,List.map_append,"+",".join("affIds"+n for n in ns)+",tetra_indices]",
          "  rw [← split_affine, ← split_tetra]",
          "  exact List.filter_append_perm isAffine _","",
          "theorem source_layout : ((V2K14Moving.rows.map (fun r => rawLookup r.sourceIndex)) ++ (Tetra.rows.map (fun r => rawLookup r.sourceIndex))).Perm catalogueRows := by",
          "  have cover : (List.range 3150).map rawLookup = catalogueRows := by",
          "    rw [indexRanges]",
          "    simp only [List.map_append,"+",".join("lookupBlock"+n for n in ns)+",catalogueRows]",
          "  have h := catalogue_indices.map rawLookup",
          "  simpa only [List.map_append,List.map_map,Function.comp_def,cover] using h","",
          "theorem affine_mass_checked (r : AffineRow) (hr : r∈V2K14Moving.rows) : rowMass r = mass (rawLookup r.sourceIndex) := by",
          "  have h : V2K14Moving.rows.all (fun r => decide (rowMass r = mass (rawLookup r.sourceIndex))) = true := by",
          "    simp [V2K14Moving.rows,"+",".join("mass"+n for n in ns)+"]",
          "  exact of_decide_eq_true (List.all_eq_true.mp h r hr)","",
          "def tetraMatches (r : Tetra.Row) : Bool := decide (r.mass = mass (rawLookup r.sourceIndex)) &&",
          "  ((tetraEnds r).map canonicalSlots).isPerm ((lookup r.sourceIndex).flatMap SlotGroup.expanded)","",
          "theorem tetra_matches : Tetra.rows.all tetraMatches = true := by decide +kernel","",
          "theorem tetra_data (r : Tetra.Row) (hr : r∈Tetra.rows) :",
          "    r.mass = mass (rawLookup r.sourceIndex) ∧ grouped (tetraEnds r) (lookup r.sourceIndex) := by",
          "  have h := List.all_eq_true.mp tetra_matches r hr",
          "  simp only [tetraMatches,Bool.and_eq_true,decide_eq_true_eq] at h",
          "  refine ⟨h.1,?_⟩", "  unfold grouped", "  exact List.isPerm_iff.mp h.2","",
          f"end {NS}",""]
    yield "V2K14MovingSourceLayout","\n".join(body)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive")
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    for name,s in modules(args.archive):
        p=HERE/(name+".lean")
        if args.check:
            if p.read_text()!=s:
                raise SystemExit(f"Reproducibility mismatch: {p}")
        else:
            p.write_text(s)


if __name__=="__main__":
    main()
