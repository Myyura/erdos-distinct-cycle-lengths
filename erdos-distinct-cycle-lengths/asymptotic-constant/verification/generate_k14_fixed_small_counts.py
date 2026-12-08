"""Certify the exact spectra and fixed endpoint groups for every affine row with at most 21 edges."""

from collections import Counter
from fractions import Fraction
import json
from math import lcm
from zipfile import ZipFile

from generate_k14_fixed_affine import ENTRY as FIXED, tree_layout
from generate_k14_moving_affine import ENTRY as MOVING
from generate_k14_moving_spectra import certificate, literal, ordered_edges
from generate_k14_fixed_spectra import fixed_topology
from generate_k14_fixed_events import module as native_module, referee_modules
from generate_residual_packing import ARCHIVE, DIGEST, OUT
from hashlib import sha256
import argparse


def module(deps,body):
    return native_module(deps,body).replace(".FixedProfile.Native",".FixedProfile.Affine.Small").replace("open Sweep","open V2K14Fixed V2MaskGraph")


def basic_module(deps,body):
    return module(deps,body).replace("open V2K14Fixed V2MaskGraph","")


def generate():
    z=ZipFile(ARCHIVE)
    moving={ordered_edges(s) for _,kind,s in json.loads(z.read(MOVING)) if kind=="g"}
    rows=[]; aff_count=0
    for ident,(mass,kind,row) in enumerate(json.loads(z.read(FIXED))):
        if kind=="dilation":
            n,edges,left,right=row; es=[(u,v,Fraction(left),Fraction(right)) for u,v in edges]
        elif row["kind"]=="affine":
            n=row["vertices"];es=[(u,v,Fraction(a),Fraction(b)) for u,v,a,b in row["edges"]]
        else:
            continue
        k=aff_count;aff_count+=1
        if len(es)>21:continue
        shape=fixed_topology(n,es)
        tree,ex,_=tree_layout(n,es); order=[i for i,_ in tree]+ex
        e=lcm(*(q.denominator for x in es for q in x[2:]))
        weights=[tuple(int(y*e) for y in es[i][2:]) for i in order]
        rows.append((k,shape,weights))
    order=lambda xs:sorted(xs,key=lambda x:(len(x),x))
    allshapes=order({s for _,s,_ in rows})
    ids={s:i for i,s in enumerate(allshapes)}
    used={}
    for low,high,space,name,chunk in [(0,15,"Spectra","V2K14Shape",4),(16,21,"MidSpectra","V2K14MidShape",1)]:
        for i,s in enumerate(order(s for s in moving if low<=len(s)<=high)):
            used[s]=(f"V2K14Moving.{space}.shape{i}",name+(f"{i//chunk:02}" if low==0 else f"{i//chunk:03}"))
    for k,s in enumerate(allshapes):
        last,shores,basis,masks=certificate(s)
        yield f"V2K14FixSmallMasks{k:03}",basic_module(["V2K14FixedCountPairs"],[f"def mask{k} : List Nat := "+literal(masks)])
        if s in used:continue
        name=f"V2K14FixSmallGraph{k:03}"; used[s]=(f"verified{k}",name)
        yield name,module(["V2MaskCertificate",f"V2K14FixSmallMasks{k:03}"],[
            f"def spectrum{k} : Spectrum := ⟨⟨{last},{literal(s)}⟩,{literal(shores)},{literal(basis)},mask{k}⟩",
            f"def verified{k} : Spectrum.Verified := ⟨spectrum{k},by decide +kernel,by decide +kernel,by decide +kernel⟩"])
    base_headers=[];batches=[]
    cache={s:certificate(s)[-1] for s in allshapes}
    for first in range(0,len(rows),8):
        batch=first//8;block=rows[first:first+8]; data=f"V2K14FixSmallCounts{batch:03}"
        body=[];shapes=set()
        for k,s,weights in block:
            sh=ids[s];shapes.add(sh);groups=Counter()
            for w in cache[s]:
                a=sum(x for i,(x,y) in enumerate(weights) if w>>i&1)
                b=sum(y for i,(x,y) in enumerate(weights) if w>>i&1)
                groups[min(a,b),max(a,b)]+=1
            body.extend([f"def weights{k} : List (Nat × Nat) := "+literal(weights),
                f"def bands{k} : List SlotGroup := ["+",".join(f"⟨({a},{b}),{m}⟩" for (a,b),m in sorted(groups.items()))+"]",
                f"theorem count{k} : matchPairs weights{k} mask{sh} bands{k} := by decide +kernel",""])
        yield data,basic_module([f"V2K14FixSmallMasks{sh:03}" for sh in sorted(shapes)],body)
        bind=f"V2K14FixSmallPhysical{batch:03}";batches.append(bind);deps={data,"V2K14FixedBandBinding"};body=[]
        for k,s,_ in block:
            source=f"V2K14FixedAffine{k//64:02}";deps.add(source)
            shape,imp=used[s];deps.add(imp)
            body.extend([f"def bound{k} : Binding := ⟨{k},{source}.rows{k%64//8}[{k%8}],{shape},bands{k}⟩",
                f"theorem valid{k} : bound{k}.Valid := ⟨by decide +kernel,count{k}⟩",""])
        body.extend([f"def bindings{batch} := ["+",".join(f"bound{k}" for k,_,_ in block)+"]",
            f"theorem checked{batch} : ∀b∈bindings{batch},b.Valid := by",f"  unfold bindings{batch}"])
        body.extend(f"  apply bind_cons valid{k}" for k,_,_ in block)
        body.append("  exact fun _ h => (List.not_mem_nil h).elim")
        yield bind,module(sorted(deps),body)
        linked=f"V2K14FixSmallLinked{batch:03}"; nums=f"V2K14FixSmallAgree{batch:03}"
        comparisons=[]
        for k,_,_ in block:
            comparisons.extend([f"theorem agree{k} : bands{k}=Data.trace{k}.groups := by decide +kernel"])
        yield nums,basic_module([data,"V2K14FixedBandGroups","V2K14FixedBandData"],comparisons)
        body=[]
        for k,_,_ in block:
            body.extend([f"def graphTrace{k} : GraphTrace := ⟨bound{k},Data.trace{k}⟩",
               f"theorem link{k} : graphTrace{k}.Valid := ⟨valid{k},by decide +kernel,⟨rfl,rfl,rfl,rfl⟩,agree{k}⟩"])
        body.extend([f"def linked{batch} : List GraphTrace := ["+",".join(f"graphTrace{k}" for k,_,_ in block)+"]",
               f"theorem checkedLinks{batch} : ∀g∈linked{batch},g.Valid := by",f"  unfold linked{batch}"])
        body.extend(f"  apply trace_cons link{k}"for k,_,_ in block)
        body.append("  exact fun _ h => (List.not_mem_nil h).elim")
        yield linked,module([nums,bind,"V2K14FixedBoundTrace"],body)
    body=["def smallBindings := "+" ++ ".join(f"bindings{k}" for k in range(len(batches))),
          "theorem smallBindings_valid : ∀ b∈smallBindings,b.Valid := by","  unfold smallBindings"]
    body.extend(f"  apply bind_append _ checked{k}" for k in reversed(range(1,len(batches))))
    body.extend(["  exact checked0","", "theorem binding_count : smallBindings.length = 574 := by",
                 "  simp only [smallBindings,List.length_append,"+",".join(f"bindings{k}" for k in range(len(batches)))+"]","  decide +kernel"])
    yield "V2K14FixedSmallPhysical",module(batches,body)
    body=["def smallTraces := "+" ++ ".join(f"linked{k}" for k in range(len(batches))),
          "theorem all_linked : ∀ b∈smallTraces,b.Valid := by","  unfold smallTraces"]
    body.extend(f"  apply trace_append _ checkedLinks{k}" for k in reversed(range(1,len(batches))))
    body.append("  exact checkedLinks0")
    yield "V2K14FixedSmallLinked",module([f"V2K14FixSmallLinked{k:03}" for k in range(len(batches))],body)



def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--check",action="store_true")
    p.add_argument("--referee-only",action="store_true",help="check only modules in the published fixed-layer entry point")
    args=p.parse_args()
    target = referee_modules() if args.referee_only else None
    if sha256(ARCHIVE.read_bytes()).hexdigest()!=DIGEST:
        raise ValueError("Unexpected packing archive")
    for name,body in generate():
        if target is not None and name not in target:
            continue
        dest=OUT/(name+".lean")
        if args.check:
            if dest.read_text()!=body:raise SystemExit(f"Fixed small spectrum mismatch: {name}")
        else:dest.write_text(body)


if __name__=="__main__":
    main()
