"""Bind the 896 fixed affine laws to their verified integral cycle-space bases."""

import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

from generate_k14_fixed_affine import HERE, ENTRY as FIXED, SHA256 as FIXED_HASH, tree_layout
from generate_k14_moving_affine import ENTRY as MOVING, SHA256 as MOVING_HASH
from generate_k14_moving_spectra import ordered_edges, literal
from generate_k14_large_affine import basis, module

NS="DistinctCycleLengths.V2K14Fixed.AffineSpectrum"


def fixed_topology(n, es):
    tr, additional, labels=tree_layout(n,[(a,b,0,0)for a,b,*_ in es])
    return tuple([(p,i+1) for i,(_,p) in enumerate(tr)] +
                 [(labels[es[j][0]],labels[es[j][1]]) for j in additional])


def modules(path):
    with ZipFile(path) as z:
        f,m=z.read(FIXED),z.read(MOVING)
    if (hashlib.sha256(f).hexdigest(),hashlib.sha256(m).hexdigest())!=(FIXED_HASH,MOVING_HASH):
        raise ValueError("Unexpected source rows")
    moving={ordered_edges(s)for _,t,s in json.loads(m) if t=="g"}
    order=lambda gs:sorted(gs,key=lambda e:(len(e),e))
    shared={}
    for low,high,space,mod,span in [(0,15,"Spectra","V2K14Shape",4),(16,21,"MidSpectra","V2K14MidShape",1)]:
        for i,e in enumerate(order(e for e in moving if low<=len(e)<=high)):
            shared[e]=(f"V2K14Moving.{space}.shape{i}",mod+format(i//span,"02"if low==0 else "03"))
    for i,e in enumerate(order(e for e in moving if len(e)>21)):
        root="V2K14Moving.LargeSpectra."
        shared[e]=(f"{root}data{i}.complete {root}valid{i} {root}unique{i}", f"V2K14LargeBasis{i//4:02}")
    fixed=[]
    for _,kind,s in json.loads(f):
        if kind=="dilation":
            n,edges,_,_=s
        elif s["kind"]=="affine":
            n,edges=s["vertices"],s["edges"]
        else:
            continue
        fixed.append(fixed_topology(n,edges))
    extra=order(set(fixed)-moving)
    if (len(fixed),len(set(fixed)),len(extra))!=(896,168,111):
        raise ValueError("Unexpected fixed topology census")
    for start in range(0,len(extra),4):
        name=f"V2K14FixedBasis{start//4:02}"
        body=["open RawBasis", ""]
        for i,e in enumerate(extra[start:start+4],start):
            last,shores,gens=basis(e)
            shared[e]=(f"data{i}.complete valid{i} unique{i}",name)
            body += [f"def data{i} : Shape := ⟨{last}, {literal(e)},",
                     f"  {literal(shores)}, {literal(gens)}⟩",
                     f"theorem valid{i} : data{i}.checked = true := by decide +kernel",
                     f"theorem unique{i} : (data{i}.basis.map Prod.fst).Nodup := by decide +kernel",
                     ""]
        yield name,module(["V2RawBasis"],NS,body)
    names=[]
    for start in range(0,len(fixed),64):
        n=start//64
        src=f"V2K14FixedAffine{n:02}"
        name=f"V2K14FixedBindings{n:02}"
        names.append(name)
        refs=[shared[e] for e in fixed[start:start+64]]
        body=["open V2MaskGraph","","set_option maxRecDepth 10000",""]
        parts=[]
        for offset in range(0,len(refs),8):
            part=offset//8
            pairs=[f"({src}.rows{part}[{k}], {term})" for k,(term,_) in enumerate(refs[offset:offset+8])]
            parts.append(f"chunk{part}")
            body += [f"def chunk{part} : List (AffineRow × Spectrum.Verified) := [",
                     "  "+",\n  ".join(pairs)+"]",
                     f"private theorem ok{part} : chunk{part}.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel",""]
        body += ["def bindings := "+" ++ ".join(parts),
                 "theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by",
                 "  simp [bindings,"+",".join(f"ok{j}"for j in range(len(parts)))+"]",
                 f"theorem source : bindings.map Prod.fst = {src}.rows := by rfl",""]
        yield name,module([src,"V2RawBasisSound",*sorted({mod for _,mod in refs})],NS+"."+name,body)
    body=["open V2MaskGraph MetricFamily MeasureTheory Finset", "",
          "def bindings := "+" ++ ".join(n+".bindings"for n in names),"",
          "theorem source_rows : bindings.map Prod.fst = affineRows := by",
          "  simp only [bindings,List.map_append,affineRows,"+",".join(n+".source"for n in names)+"]","",
          "theorem actual_row (p : AffineRow × Spectrum.Verified) (hp : p∈bindings) :",
          "    ∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C) =",
          "      (p.2.data.masks.map (fun w => p.1.band (V2XorCatalogue.decode p.1.edges w))).sum := by",
          "  have h : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by",
          "    simp [bindings,"+",".join(n+".aligned"for n in names)+"]",
          "  exact Spectrum.checked_band_sum (List.all_eq_true.mp h p hp)",""]
    yield "V2K14FixedAffineSpectra",module(["V2K14FixedAffine",*names],NS,body)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    for name,body in modules(args.archive):
        path=HERE/(name+".lean")
        if args.check:
            if path.read_text()!=body:
                raise SystemExit(f"Reproducibility mismatch: {path}")
        else:
            path.write_text(body)


if __name__=="__main__":
    main()
