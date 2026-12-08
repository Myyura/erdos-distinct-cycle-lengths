"""Bind every moving affine cycle to its cell endpoints and its source histogram."""
import argparse
from collections import defaultdict
from functools import reduce
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from zipfile import ZipFile

from generate_k14_fixed_affine import tree_layout
from generate_k14_large_affine import ARCHIVE, ENTRY, SHA256, OUT, basis, ordered_edges
from generate_k14_large_tapes import cycle_words
from generate_k14_moving_spectra import literal

SPACE = "DistinctCycleLengths.V2K14Moving.GroupChecks"


def lean_module(imports, namespace, lines):
    return "\n".join(["module", *["public import DistinctCycleLengths."+m for m in imports],
                      "", "@[expose] public section", "namespace "+namespace,
                      "open RawBasis", "set_option maxRecDepth 30000",
                      "set_option maxHeartbeats 4000000", "set_option exponentiation.threshold 20000",
                      "", *lines, "", "end "+namespace, ""])


def normalized(spec):
    labels = {v:i for i,v in enumerate(sorted({v for u,w,_,_ in spec for v in (u,w)}))}
    edges = [(labels[u],labels[v],l,h) for u,v,l,h in spec]
    tree, other, _ = tree_layout(len(labels),edges)
    order = [i for i,_ in tree]+other
    factor=reduce(gcd,[320, *(v for _,_,l,h in edges for v in (l,h))])
    return factor, [(edges[i][2]//factor,edges[i][3]//factor) for i in order]


def prepare():
    with ZipFile(ARCHIVE) as archive:
        raw=archive.read(ENTRY)
    if sha256(raw).hexdigest()!=SHA256:raise ValueError("Unexpected moving-row source")
    rows=[(i,ordered_edges(s),*normalized(s)) for i,(_,k,s) in enumerate(json.loads(raw)) if k=="g"]
    ranges=[sorted({e for _,e,_,_ in rows if len(e)<=15},key=lambda e:(len(e),e)),
            sorted({e for _,e,_,_ in rows if 15<len(e)<=21},key=lambda e:(len(e),e)),
            sorted({e for _,e,_,_ in rows if len(e)>21},key=lambda e:(len(e),e))]
    shapes={}
    for group,layouts in enumerate(ranges):
        for index,edges in enumerate(layouts):
            span, selected=cycle_words(edges,basis(edges)[2])
            faces=[(j,span[j]) for j in selected]
            shapes[edges]=(group,index,faces)
    return rows,shapes


def references(group,si):
    if group==2:
        return (f"V2K14LargeBasis{si//4:02}",f"RawBasis.wordAt V2K14Moving.LargeSpectra.data{si}.basis")
    mod=f"V2K14GroupWords{group}_{si//8:02}"
    return mod, f"fun i => (masks{group}_{si}[i]?).getD 0"


def raw_words(shapes):
    for group in [0,1]:
        part=sorted([(idx,faces) for g,idx,faces in shapes.values() if g==group])
        for start in range(0,len(part),8):
            body=[f"def masks{group}_{i} : Array Nat := #"+literal(w for _,w in faces)
                  for i,faces in part[start:start+8]]
            yield f"V2K14GroupWords{group}_{start//8:02}",lean_module(["V2RawBandGroups"],SPACE,body)


def split_groups(groups, allowed=200):
    block, count = [], 0
    for pair, positions in groups:
        if block and count+len(positions)>allowed:
            yield block
            block,count=[],0
        block.append((pair,positions))
        count+=len(positions)
    if block:yield block


def endpoint_groups(group,faces,factor,weights):
    by_ends=defaultdict(list)
    for ordinal,(j,w) in enumerate(faces):
        a=b=0
        while w:
            e=(w & -w).bit_length()-1
            x,y=weights[e];a+=factor*x;b+=factor*y;w&=w-1
        assert 0<a!=b and 0<b
        by_ends[min(a,b),max(a,b)].append(j if group==2 else ordinal)
    return by_ends


def slot_report(index,source,groups):
    name=f"V2K14GroupReport{index:04}"
    ns=f"{SPACE}.R{index}"
    body=["open V2K14.Ledger", ""]
    labels=[]
    for k,part in enumerate(split_groups(sorted(groups.items()))):
        labels.append(f"reported{k}")
        values=[f"⟨({a},{b}),{len(cs)}⟩" for (a,b),cs in part]
        body.extend([f"def reported{k} : List SlotGroup := ["+",".join(values)+"]",
                     f"theorem partReport{k} : part{k}.map reportedSlots = reported{k} := by decide +kernel"])
    body.extend(["def report := "+" ++ ".join(labels),
                 f"theorem compressed_report : groups.map reportedSlots = report := by",
                 "  simp only [groups,report,List.map_append,"+",".join(f"partReport{k}" for k in range(len(labels)))+"]",
                 f"theorem source_report : report = MovingHistogram.lookup {source} := by decide +kernel",
                 f"theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup {source} :=",
                 "  compressed_report.trans source_report"])
    return name,lean_module([f"V2K14GroupEvidence{index:04}","V2RawReportedSlots","V2K14MovingHistogram"],ns,body)


def source_parts(i, row, descriptor):
    source, _, factor, weights=row
    group,si,faces=descriptor
    dependency,word=references(group,si)
    by_ends=endpoint_groups(group,faces,factor,weights)
    cardinal=len(faces) if group<2 else 1 << len(basis(row[1])[2])
    name=f"V2K14GroupEvidence{i:04}"
    ns=f"{SPACE}.R{i}"
    body=[f"def weights : List (Nat × Nat) := {literal(weights)}",
          f"def word : Nat → Nat := {word}",
          f"def endpoints (i : Nat) := slots {factor} weights (word i)", ""]
    used, names=0,[]
    for k,part in enumerate(split_groups(sorted(by_ends.items()))):
        var=f"part{k}";names.append(var)
        vals=[f"⟨({ab[0]},{ab[1]}),{literal(indices)}⟩" for ab,indices in part]
        before=used
        for _,positions in part:
            for j in positions:
                assert not(used & (1<<j));used|=1<<j
        body.extend([f"def {var} : List BandGroup := [", "  "+",\n  ".join(vals)+"]",
                     f"theorem mark{k} : marks ({var}.flatMap BandGroup.indices) 0x{before:x} = some 0x{used:x} := by decide +kernel",
                     f"theorem ends{k} : {var}.all (groupCheck {cardinal} endpoints) := by decide +kernel",
                     f"theorem strict{k} : {var}.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel",""])
    body.extend(["def groups : List BandGroup := "+" ++ ".join(names),
                 f"def tape : Nat := 0x{used:x}",
                 "theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by",
                 "  unfold groups tape"])
    if len(names)>1:body.append("  simp only [List.flatMap_append]")
    body.extend(f"  apply marks_append _ _ _ _ _ ?_ mark{k}" for k in range(len(names)-1,0,-1))
    body.extend(["  exact mark0",
                 f"theorem endpoints_ok : groups.all (groupCheck {cardinal} endpoints) := by",
                 "  simp [groups,"+",".join(f"ends{k}" for k in range(len(names)))+"]",
                 "theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by",
                 "  simp [groups,"+",".join(f"strict{k}" for k in range(len(names)))+"]"])
    yield name,lean_module(["V2RawBandGroups",dependency],ns,body)


def physical_part(rows,shapes,start,stop):
    source=f"V2K14MovingAffine{start//128:02}"
    namespace=f"DistinctCycleLengths.V2K14Moving.GroupChecks"
    mod=f"V2K14GroupRows{start//8:03}"
    imports=[source,"V2BandGroupRows"]
    body=["open V2MaskGraph V2K14Fixed", ""]
    # Large cycle-space witnesses are checked in small import groups to
    # keep each Lean process below the documented memory bound.
    stride = 1 if 348 <= start//8 <= 350 else 4 if start//8 > 350 else 8
    submodules = []
    for i in range(start, stop):
        r,edges,factor,weights=rows[i]
        group,si,faces=shapes[edges]
        R=f"R{i}"
        name=f"V2K14GroupEvidence{i:04}"
        imports.append(name)
        if group<2:
            shape=f"V2K14Shape{si//4:02}" if group==0 else f"V2K14MidShape{si:03}"
            imports.append(shape)
            ref=("Spectra" if group==0 else "MidSpectra")+f".shape{si}"
            enumeration="explicit_masks _"
        else:
            shape=f"V2K14LargeTape{si:03}"
            imports.append(shape)
            a=f"LargeSpectra.data{si}"
            arguments=f"{a} LargeSpectra.valid{si} LargeSpectra.unique{si}"
            ref=f"({arguments.split()[0]}.complete LargeSpectra.valid{si} LargeSpectra.unique{si})"
            enumeration=f"canonical_masks {arguments} LargeSpectra.Tape{si:03}.bits LargeSpectra.Tape{si:03}.valid"
        n=len(faces) if group<2 else 1 << len(basis(edges)[2])
        alignment = "(by decide +kernel)"
        if group == 2 and start//8 >= 348:
            imports.append("V2BandMarkedTape")
            token = f"LargeSpectra.Tape{si:03}.bits LargeSpectra.Tape{si:03}.valid"
            ref = f"({a}.fromTape LargeSpectra.valid{si} LargeSpectra.unique{si} {token})"
            enumeration = f"masks_on_tape {arguments} {token}"
            alignment = f"(by change (layout {a}.layout.graph == layout r.graph) = true; decide +kernel)"
        histcheck="    decide +kernel"
        if start//8 >= 348 and len(faces)>800:
            checked=slot_report(i,r,endpoint_groups(group,faces,factor,weights))
            yield checked
            imports.append(checked[0])
            histcheck=f"    exact {R}.catalogue_report"
        rr=f"{source}.part{(i%128)//8}[{i%8}]"
        body+= [f"theorem row{i} : RowHistogram ({rr}) := by",
                f"  let r := {rr}",f"  let s := {ref}",
                f"  apply row_histogram r s {alignment} (by decide +kernel) (by decide +kernel) {R}.groups {R}.strict",
                f"  · rw [show r.sourceIndex = {r} by decide +kernel]",histcheck,
                f"  · exact physical_grouped r s.data.masks {n} {R}.tape {R}.word ({enumeration}) {R}.groups",
                f"      {R}.marked (by",
                f"        rw [show 320/r.edgeDen = {factor} by decide +kernel, show r.weights = {R}.weights by decide +kernel]",
                f"        exact {R}.endpoints_ok) (sorted_of_strict _ {R}.strict)", ""]
        if stride < 8 and ((i-start+1) % stride == 0 or i+1 == stop):
            name = mod + f"Piece{(i-start)//stride}"
            submodules.append(name)
            yield name,lean_module(list(dict.fromkeys(imports)),namespace,body)
            imports=[source,"V2BandGroupRows"]
            body=["open V2MaskGraph V2K14Fixed", ""]
    if submodules:
        imports=submodules
    part=f"{source}.part{(start%128)//8}"
    body += [f"theorem {mod}_covered : ∀ r ∈ {part}, RowHistogram r := by",
             "  intro r hr","  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr",
             f"  have bound : i < {stop-start} := hi",
             "  interval_cases i"]
    body += [f"  · exact row{i}" for i in range(start,stop)]
    yield mod,lean_module(list(dict.fromkeys(imports)),namespace,body)


def summaries(count):
    block_names=[]
    for start in range(0,count,128):
        index=start//128
        source=f"V2K14MovingAffine{index:02}"
        name=f"V2K14GroupChecked{index:02}"
        parts=[f"V2K14GroupRows{j//8:03}" for j in range(start,min(start+128,count),8)]
        block_names.append(name)
        body=[f"theorem {name}_covered : ∀ r ∈ {source}.rows, RowHistogram r := by",f"  unfold {source}.rows"]
        body.extend(f"  apply rows_append _ {part}_covered" for part in reversed(parts[1:]))
        body+= [f"  exact {parts[0]}_covered"]
        yield name,lean_module(parts,SPACE,body)
    body=["theorem verified_affine_histograms : ∀ r ∈ rows, RowHistogram r := by","  unfold rows"]
    body.extend(f"  apply rows_append _ {b}_covered" for b in reversed(block_names[1:]))
    body.append(f"  exact {block_names[0]}_covered")
    yield "V2K14AllAffineHistograms",lean_module(["V2K14MovingAffine",*block_names],SPACE,body)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first",type=int,default=0)
    parser.add_argument("--stop",type=int,default=3106)
    parser.add_argument("--words",action="store_true")
    parser.add_argument("--physical",action="store_true")
    parser.add_argument("--only-physical",action="store_true")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    rows,shapes=prepare()
    def save(items):
        for name,body in items:
            path=OUT/(name+".lean")
            if args.check:
                if path.read_text()!=body:raise SystemExit(f"Source differs: {name}")
            else:path.write_text(body)
    if args.words:save(raw_words(shapes))
    if args.physical or args.only_physical:
        if args.first==0 and args.stop==len(rows):save(summaries(len(rows)))
        if args.first%8 or (args.stop%8 and args.stop!=len(rows)):
            raise ValueError("Use complete source groups of eight for --physical")
        for i in range(args.first,args.stop,8):save(physical_part(rows,shapes,i,min(i+8,args.stop)))
    if args.only_physical:raise SystemExit(0)
    for i in range(args.first,args.stop):
        save(source_parts(i,rows[i],shapes[rows[i][1]]))
