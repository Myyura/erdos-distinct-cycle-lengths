"""Build exact, per-row sweeps of the 81,502 affine fixed endpoint groups."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

from generate_k14_fixed_events import native_inputs, joined, module as native_module
from generate_residual_packing import ARCHIVE, DIGEST, OUT


def read_groups(fixed):
    for index, (mass, kind, row) in enumerate(json.loads((fixed.BASE/"fixed-rows.json").read_text())):
        if kind == "dilation":
            n, pairs, start, end = row
            edges = [(a,b,Fraction(start),Fraction(end)) for a,b in pairs]
        elif row["kind"] == "affine":
            n = row["vertices"]
            edges = [(a,b,Fraction(x),Fraction(y)) for a,b,x,y in row["edges"]]
        else:
            continue
        den = lcm(*(x.denominator for edge in edges for x in edge[2:]))
        integer_edges = [(a,b,int(den*x),int(den*y)) for a,b,x,y in edges]
        hist, _ = fixed.count(n,integer_edges)
        yield index,mass,den,sorted(hist.items())


def prepare(laws, knots, hists):
    locate={t:i for i,t in enumerate(knots)}
    source_offsets=[0]
    for xs in laws:
        source_offsets.append(source_offsets[-1]+len(xs))
    groups=[]; cuts=[]; traces=[]; witnesses=0
    for row,weight,den,hist in hists:
        tally=len(groups);offset=len(cuts)
        wt=Fraction(weight)
        mult=lcm(*(b-a for (a,b),mu in hist))
        xs=laws[row]
        boundaries={lo:(hi,source_offsets[row]+i,coeff) for i,(lo,hi,coeff,_,_) in enumerate(xs)}
        points=sorted({z for (a,b),_ in hist for z in (Fraction(a,den),Fraction(b,den))} |
                      {z for lo,hi,*_ in xs for z in (lo,hi)})
        event_ids=defaultdict(list);delta=defaultdict(int)
        idx={p:i for i,p in enumerate(points)}
        for ii,((a,b),cn) in enumerate(hist):
            lo,hi=Fraction(a,den),Fraction(b,den)
            units=cn*(mult//(b-a))
            groups.append((a,b,cn,units,idx[lo],idx[hi],len(event_ids[lo]),len(event_ids[hi])))
            event_ids[lo].append(2*ii);event_ids[hi].append(2*ii+1)
            delta[lo]+=units;delta[hi]-=units
        total=0;span=None
        for k,p in enumerate(points):
            total+=delta[p]
            if p in boundaries:
                span=boundaries[p]
            if total:
                if span is None or not points[k+1]<=span[0] or wt*den*total*10**22>span[2]*mult:
                    raise ValueError(f"Row {row} unmatched affine capacity at {p}")
                witnesses+=1
            cuts.append((locate[p],total,span[1] if total else 0,event_ids[p]))
        assert total==0
        traces.append((row,wt.numerator,wt.denominator,den,mult,len(hist),len(points),tally,offset))
    if (len(groups),len(cuts),len(traces),witnesses)!=(81502,97410,896,78525):
        raise ValueError("Unexpected affine trace census")
    return groups,cuts,traces


def module(deps,body):
    return native_module(deps,body).replace(".FixedProfile.Native",".FixedProfile.Affine.Data")


def angle(piece):
    return "⟨"+",".join(map(str,piece))+"⟩"


def cut_format(piece):
    i,u,s,refs=piece
    return f"⟨{i},{u},{s},["+",".join(map(str,refs))+"]⟩"


def generate(laws,knots,hists):
    bands,cuts,traces=prepare(laws,knots,hists)
    modules=[];catalogue=[]
    for tag,t,rows,fmt in [("B","Band",bands,angle),("C","Cut",cuts,cut_format)]:
        for offset in range(0,len(rows),1024):
            k=offset//1024; name=f"V2K14AffineRaw{tag}{k:03}";modules.append(name)
            bs=[];body=[]
            for start in range(offset,min(offset+1024,len(rows)),64):
                var=f"block{tag}{start//64}";bs.append(var)
                body.extend([f"def {var} : Array {t} := #[",",\n".join(map(fmt,rows[start:start+64]))+"]",""])
            body.append(f"def page{tag}{k} : Array (Array {t}) := #["+ ",".join(bs)+"]")
            yield name,module(["V2K14FixedBandTrace"],body)
        size=(len(rows)+1023)//1024; dirs=[]
        for start in range(0,size,12):
            var=f"directory{tag}{start//12}";dirs.append(var)
            catalogue.append(f"def {var} : Array (Array (Array {t})) := #["+",".join(f"page{tag}{j}" for j in range(start,min(size,start+12)))+"]")
        catalogue.extend([f"def volume{tag} := #["+",".join(dirs)+"]",
              f"def fetch{tag} (i : Nat) : {t} :=",
              f"  let d := (volume{tag}[i/12288]?).getD #[]",
              "  let p := (d[i/1024%12]?).getD #[]",
              "  let b := (p[i/64%16]?).getD #[]",
              "  (b[i%64]?).getD default",""])
    for k,(i,m,d,e,v,n,l,bo,co) in enumerate(traces):
        catalogue.append(f"def trace{k} : Trace := ⟨{i},{m},{d},{e},{v},{n},{l},(fun j => fetchB ({bo}+j)),(fun j => fetchC ({co}+j))⟩")
    yield "V2K14FixedBandData",module(modules,catalogue)
    checked_modules=[]; buffer=[];proofs=[];locations={};weight=0
    dep_base=["V2K14FixedBandData","V2K14FixRaw","V2K14FixedBandChecks"]
    def flush():
        nonlocal buffer,weight
        label=f"V2K14FixBandProof{len(checked_modules):03}";checked_modules.append(label)
        out=module(dep_base,buffer);buffer=[];weight=0
        return label,out
    for k,(_,_,_,_,_,n,l,_,_) in enumerate(traces):
        checked={}
        for label,stop,meth in [("B",n,"sourceCheck"),("C",l,"locationCheck")]:
            parts=[]
            for start in range(0,stop,32):
                end=min(stop,start+32)
                if weight+end-start>1024 and buffer:
                    yield flush()
                name=f"pass{label}{k}_{start}";parts.append(name)
                locations[name]=len(checked_modules)
                buffer.extend([f"theorem {name} : Checked (trace{k}.{meth} Native.sweep) {start} {end} :=",
                               f"  checked_range _ {start} {end-start} (by decide +kernel)"])
                weight+=end-start
            checked[label]=parts
        proofs.append((checked["B"],checked["C"]))
    if buffer:
        yield flush()
    headers=[]
    for first in range(0,896,32):
        name=f"V2K14FixBandValid{first//32:02}";headers.append(name);body=[]
        for k in range(first,min(896,first+32)):
            bp,cp=proofs[k]
            body.extend([f"theorem traceValid{k} : trace{k}.Valid Native.sweep :=",
                "  Trace.valid_of_checks _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                f"    (fun i hi => {joined(bp)} i (Nat.zero_le _) hi)",
                f"    (fun i hi => {joined(cp)} i (Nat.zero_le _) hi)"])
        used=sorted({locations[proof] for k in range(first,min(896,first+32))
                     for checks in proofs[k] for proof in checks})
        batch=first//32
        body.extend([f"def traceGroup{batch} : List Trace := ["+",".join(f"trace{k}" for k in range(first,min(896,first+32)))+"]",
                     f"theorem groupValid{batch} : ∀ a∈traceGroup{batch}, a.Valid Native.sweep := by",
                     f"  unfold traceGroup{batch}"])
        body.extend(f"  apply valid_cons traceValid{k}" for k in range(first,min(896,first+32)))
        body.append("  exact fun _ h => (List.not_mem_nil h).elim")
        yield name,module([checked_modules[j] for j in used],body)
    body=["def traces : List Trace := "+" ++ ".join(f"traceGroup{k}" for k in range(28)),
          "theorem valid_traces : ∀ a∈traces,a.Valid Native.sweep := by", "  unfold traces"]
    body.extend(f"  apply valid_append _ groupValid{k}" for k in reversed(range(1,28)))
    body.append("  exact groupValid0")
    yield "V2K14FixedBandTraces",module(headers,body)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--check",action="store_true");args=p.parse_args()
    if sha256(ARCHIVE.read_bytes()).hexdigest()!=DIGEST:
        raise ValueError("Unexpected packing archive")
    with tempfile.TemporaryDirectory() as tmp:
        with ZipFile(ARCHIVE) as z:z.extractall(tmp)
        sys.path.insert(0,str(Path(tmp)/"packing-certificate"))
        import fixed
        laws,knots=native_inputs(fixed);hists=list(read_groups(fixed))
    for name,body in generate(laws,knots,hists):
        dest=OUT/(name+".lean")
        if args.check:
            if body!=dest.read_text():raise SystemExit(f"Affine trace mismatch: {name}")
        else:dest.write_text(body)


if __name__=="__main__":
    main()
