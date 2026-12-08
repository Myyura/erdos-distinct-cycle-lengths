"""Certify short-reservoir separation on non-affine fixed graph laws."""
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from math import lcm
from zipfile import ZipFile
from generate_k14_fixed_affine import ENTRY, HERE, SHA256, tree_layout
from generate_k14_girth import potentials


def files(archive):
    with ZipFile(archive) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest()!=SHA256:
        raise ValueError("unexpected fixed input")
    groups = defaultdict(list)
    for _,kind,spec in json.loads(raw):
        if kind=="dilation" or spec["kind"]=="affine" or "edges" not in spec:
            continue
        k=spec["kind"]
        coords=[[Fraction(x) for x in e[2:]] for e in spec["edges"]]
        den=lcm(*(x.denominator for row in coords for x in row))
        if "simplex" in k:
            form="simplex"
            den *= len(coords[0])
            bound=list(map(min,coords))
        else:
            form="tilted" if "tilted" in k else "product" if "product" in k or "box" in k else "sphere"
            bound=[row[0]-sum(map(abs,row[1:])) for row in coords]
        edges=[(e[0],e[1],w,w) for e,w in zip(spec["edges"],bound)]
        tree,other,_=tree_layout(spec["vertices"],edges)
        order=[i for i,_ in tree]+other
        nums="["+",".join(str(int(den*bound[i])) for i in order)+"]"
        groups[form].append("⟨"+nums+","+potentials(edges,True,den)+"⟩")
    names=defaultdict(list)
    for form,records in groups.items():
        for first in range(0,len(records),4):
            name=f"V2K14Special{form.title()}{first//4:02}"
            names[form].append(name)
            scope="DistinctCycleLengths.V2K14Fixed"
            lines=["module", "public import DistinctCycleLengths.V2K14SpecialGirth", "",
                   "@[expose] public section",f"namespace {scope}","open V2K14.Girth MeasureTheory Finset Set MetricFamily",
                   "set_option maxRecDepth 16000","set_option maxHeartbeats 6000000",""]
            for i,cert in enumerate(records[first:first+4],first):
                row="tiltedRow" if form=="tilted" else f"{form}Row{i:02}"
                base= row+".sphere" if form=="tilted" else row
                chart="sphere" if form=="tilted" else form
                lines += [f"private def {row}Floor : FloorTable := {cert}",
                          f"private theorem {row}Checks : {chart}Check {base} {row}Floor := by decide +kernel",
                          f"theorem {row}Head : {form}Clear {row} :=",
                          f"  {form}Cleared (r:={row}) (c:={row}Floor) {row}Checks", ""]
            lines += [f"end {scope}",""]
            yield name,"\n".join(lines)
    lines=["module"]
    lines.extend("public import DistinctCycleLengths."+name for ns in names.values() for name in ns)
    lines+=["", "@[expose] public section","namespace DistinctCycleLengths.V2K14Fixed",
            "open Finset MeasureTheory MetricFamily V2K14.Girth",""]
    for form in ("sphere","product","simplex"):
        count=len(groups[form])
        typ=form.capitalize()+"Row"
        clear=form+"Clear"
        lines += [f"private theorem {form}Family_zero (rs : List {typ}) (ok : ∀ r ∈ rs, {clear} r) :",
                  f"    ({form}Family rs).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by",
                  "  unfold cycleMeasure", "  rw [Measure.finsetSum_apply]",
                  "  exact sum_eq_zero (fun i _ => ok rs[i] (List.getElem_mem ..))", "",
                  f"theorem {form}_head : ({form}Family {form}Rows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by",
                  f"  apply {form}Family_zero", f"  simp only [{form}Rows,List.forall_mem_cons]",
                  "  exact ⟨"+",".join(f"{form}Row{i:02}Head" for i in range(count))+",List.forall_mem_nil _⟩", ""]
    lines+=["end DistinctCycleLengths.V2K14Fixed",""]
    yield "V2K14SpecialHead","\n".join(lines)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive")
    cli.add_argument("--check",action="store_true")
    args=cli.parse_args()
    for name,text in files(args.archive):
        p=HERE/(name+".lean")
        if args.check:
            if p.read_text()!=text: raise ValueError(f"generated module differs: {p}")
        elif not p.exists() or p.read_text()!=text:
            p.write_text(text)
