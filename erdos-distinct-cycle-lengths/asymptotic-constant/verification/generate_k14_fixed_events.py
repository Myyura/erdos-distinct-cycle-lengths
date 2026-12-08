"""Certify all original fixed-row jumps and their summed polynomial at each knot."""

import argparse
import json
import sys
import tempfile
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

from generate_residual_packing import ARCHIVE, DIGEST, OUT

NS="DistinctCycleLengths.V2K14.Ledger.FixedProfile"
CHUNK=1024
PAGE=64


def referee_modules():
    """Names required by the published fixed-layer import closure."""
    seen = set()
    todo = ["V2K14FixedRefereeChecks"]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        with (OUT / (name.replace(".", "/") + ".lean")).open() as source:
            for line in source:
                if line.startswith("public import DistinctCycleLengths.") or line.startswith("import DistinctCycleLengths."):
                    todo.append(line.strip().split()[-1].removeprefix("DistinctCycleLengths."))
                elif line.startswith(("@[", "namespace ", "/-!")):
                    break
    return seen


def native_inputs(fixed):
    laws=[]
    knots={Fraction(i,320) for i in range(fixed.JFINAL+1)}
    knots.update(Fraction(2*i,3)/fixed.lam for i in range(2,fixed.KSTOP+4)
                 if Fraction(2*i,3)<=fixed.T)
    knots.update([Fraction(4,3)/fixed.lam,Fraction(403,300)/fixed.lam])
    for mass,kind,row in json.loads((fixed.BASE/"fixed-rows.json").read_text()):
        _,_,law=fixed.law(kind,row)
        spans=[]
        for l,h,a,b,c in fixed.rpoly(law):
            coeff=tuple(-(-q.numerator//q.denominator) for z in (a,b,c)
                        for q in [Fraction(z)*Fraction(mass)*fixed.M])
            spans.append((l,h,*coeff))
            knots.update([l,h])
        laws.append(spans)
    # The native file also records zero jumps. Some such breakpoints are
    # still present in the residual mesh and must keep their native indices.
    return laws,sorted(knots)


def tables(laws,knots):
    index={x:i for i,x in enumerate(knots)}
    entries=[]
    refs=[[]for _ in knots]
    for row,spans in enumerate(laws):
        for lo,hi,a,b,c in spans:
            i=len(entries);l=index[lo];h=index[hi]
            entries.append((row,l,h,len(refs[l]),len(refs[h]),a,b,c))
            refs[l].append(2*i);refs[h].append(2*i+1)
    acc=[0,0,0];breaks=[]
    for x,group in zip(knots,refs):
        for tag in group:
            sign=(-1 if tag%2 else 1)
            for j,c in enumerate(entries[tag//2][5:]):
                acc[j]+=sign*c
        breaks.append((x.numerator,x.denominator,group,*acc))
    if (len(entries),len(breaks),acc)!=(100181,49052,[0,0,0]):
        raise ValueError("Unexpected fixed-row jump census")
    return entries,breaks


def fmt_source(x):
    r,l,h,e,f,a,b,c=x
    return f"⟨{r},{l},{h},{e},{f},({a},{b},{c})⟩"


def fmt_knot(x):
    u,v,refs,a,b,c=x
    return f"⟨{u},{v},["+",".join(map(str,refs))+f"],({a},{b},{c})⟩"


def module(imports,lines):
    return "\n".join(["module",*["public import DistinctCycleLengths."+x for x in imports],"",
                      "@[expose] public section",f"namespace {NS}.Native", "open Sweep","",
                      "set_option maxRecDepth 20000","set_option maxHeartbeats 0","",*lines,"",
                      f"end {NS}.Native",""])


def joined(xs):
    if len(xs)==1:
        return xs[0]
    middle=len(xs)//2
    return f"(Sweep.Checked.join {joined(xs[:middle])} {joined(xs[middle:])})"


def generate(laws,knots):
    source,grid=tables(laws,knots)
    data_names=[]
    tablesets=[("S","SourcePiece",source,fmt_source,"checkSource"),
               ("K","Knot",grid,fmt_knot,"checkKnot")]
    def raw_name(tag,j):return f"V2K14FixRaw{tag}{j:03}"
    for tag,t,rows,fmt,_ in tablesets:
        groups=[]
        for pi in range(0,len(rows),CHUNK):
            j=pi//CHUNK;mod=raw_name(tag,j);data_names.append(mod)
            names=[];body=[]
            for k in range(pi,min(pi+CHUNK,len(rows)),PAGE):
                name=f"block{tag}{k//PAGE}";names.append(name)
                body += [f"def {name} : Array {t} := #[",
                         ",\n".join(fmt(x)for x in rows[k:k+PAGE])+"]",""]
            name=f"page{tag}{j}";groups.append(name)
            body += [f"def {name} : Array (Array {t}) := #["+",".join(names)+"]"]
            yield mod,module(["V2K14FixedEvents"],body)
    code=[]
    for tag,t,rows,fmt,_ in tablesets:
        n=(len(rows)+CHUNK-1)//CHUNK
        outer=[]
        for k in range(0,n,12):
            name=f"directory{tag}{k//12}";outer.append(name)
            code += [f"def {name} : Array (Array (Array {t})) := #["+",".join(f"page{tag}{j}"for j in range(k,min(k+12,n)))+"]"]
        name=f"volume{tag}";code += [f"def {name} := #["+",".join(outer)+"]"]
        code += [f"def get{tag} (i : Nat) : {t} :=",
                 f"  let superPage := ({name}[i / {CHUNK*12}]?).getD #[]",
                 f"  let page := (superPage[i / {CHUNK} % 12]?).getD #[]",
                 f"  let block := (page[i / {PAGE} % {CHUNK//PAGE}]?).getD #[]",
                 f"  (block[i % {PAGE}]?).getD default",""]
    code += ["def sweep : Sweep := ⟨100181,49052,getS,getK⟩"]
    yield "V2K14FixRaw",module(data_names,code)
    checked_names=[]
    for tag,_,rows,_,p in tablesets:
        for start in range(0,len(rows),CHUNK):
            lo=start;hi=min(start+CHUNK,len(rows))
            name=f"V2K14FixChecks{tag}{lo//CHUNK:03}";checked_names.append(name)
            small=[];body=[]
            for off in range(lo,hi,32):
                end=min(hi,off+32);lbl=f"test{tag}{off}";small.append(lbl)
                body += [f"private theorem {lbl} : Checked (sweep.{p}) {off} {end} :=",
                         f"  checked_range _ {off} {end-off} (by decide +kernel)"]
            body += [f"theorem checked{tag}{lo//CHUNK} : Checked (sweep.{p}) {lo} {hi} :=",f"  {joined(small)}"]
            yield name,module(["V2K14FixRaw"],body)
    services=[(tag,joined([f"checked{tag}{j}"for j in range((len(rows)+CHUNK-1)//CHUNK)]))
              for tag,_,rows,_,_ in tablesets]
    body=["theorem verified : sweep.Valid where",
          f"  sources := fun i hi => {services[0][1]} i (Nat.zero_le _) hi",
          f"  events := fun i hi => {services[1][1]} i (Nat.zero_le _) hi","",
          "theorem native_coefficients (j : Nat) (bound : j < 49052) :",
          "    ∑ i : Fin 100181, sweep.activeCoeff i.val j = (getK j).coeff :=",
          "  sweep.native_total verified j bound"]
    yield "V2K14FixedNativeTotals",module(checked_names,body)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    p.add_argument("--referee-only",action="store_true",help="check only modules in the published fixed-layer entry point")
    args=p.parse_args()
    target = referee_modules() if args.referee_only else None
    if sha256(ARCHIVE.read_bytes()).hexdigest()!=DIGEST:
        raise ValueError("Unrecognized packing archive")
    with tempfile.TemporaryDirectory()as tmp:
        with ZipFile(ARCHIVE)as z:z.extractall(tmp)
        sys.path.insert(0,str(Path(tmp)/"packing-certificate"))
        import fixed
        laws,knots=native_inputs(fixed)
    for name,body in generate(laws,knots):
        if target is not None and name not in target:
            continue
        dest=OUT/(name+".lean")
        if args.check:
            if dest.read_text()!=body:raise SystemExit(f"Reproducibility mismatch: {dest}")
        else:dest.write_text(body)


if __name__=="__main__":
    main()
