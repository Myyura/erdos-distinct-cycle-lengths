"""Rebuild the exact moving cycle spectra for all affine rows through 15 edges."""
import argparse
import hashlib
import json
from collections import defaultdict
from zipfile import ZipFile

from generate_k14_fixed_affine import HERE, tree_layout
from generate_k14_moving_affine import ENTRY, SHA256


def literal(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def ordered_edges(spec):
    labels = {v: i for i, v in enumerate(sorted({v for a,b,_,_ in spec for v in (a,b)}))}
    edges = [(labels[a], labels[b], l, h) for a,b,l,h in spec]
    tree, other, bfs = tree_layout(len(labels), edges)
    return tuple([(p,i+1) for i,(_,p) in enumerate(tree)] +
                 [(bfs[edges[k][0]], bfs[edges[k][1]]) for k in other])


def certificate(edges):
    last = max(v for pair in edges for v in pair)
    shores = [1 << (j+1) for j in range(last)]
    for j in reversed(range(last)):
        parent = edges[j][0]
        if parent:
            shores[parent-1] |= shores[j]
    basis = []
    for i, (u,v) in enumerate(edges[last:], last):
        w = (1 << i) + sum(1 << j for j, cut in enumerate(shores) if ((cut >> u) ^ (cut >> v)) & 1)
        basis.append((i,w))
    span = [0]
    for _,f in reversed(basis):
        span += [w ^ f for w in span]
    # Independent test via incidence degrees and a search of the selected edges.
    masks = []
    for w in span:
        adjacency = defaultdict(list)
        for i,(u,v) in enumerate(edges):
            if w & (1 << i):
                adjacency[u].append(v)
                adjacency[v].append(u)
        if not adjacency or any(len(adj) != 2 for adj in adjacency.values()):
            continue
        queue = [next(iter(adjacency))]
        visited = set(queue)
        while queue:
            for b in adjacency[queue.pop()]:
                if b not in visited:
                    visited.add(b)
                    queue.append(b)
        if len(visited) == len(adjacency):
            masks.append(w)
    return last, shores, basis, masks


def generate(archive, medium=False):
    lower, upper = (16, 21) if medium else (0, 15)
    per_file = 1 if medium else 4
    tag = "Mid" if medium else ""
    space = "MidSpectra" if medium else "Spectra"
    source_pred = f"({lower} ≤ r.edges && r.edges ≤ {upper})" if lower else f"r.edges ≤ {upper}"
    with ZipFile(archive) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected moving-row source.")
    occurrences = []
    for _, kind, spec in json.loads(raw):
        if kind == "g":
            occurrences.append(ordered_edges(spec) if lower <= len(spec) <= upper else None)
    shapes = sorted(set(e for e in occurrences if e), key=lambda e: (len(e),e))
    index = {e:i for i,e in enumerate(shapes)}
    descriptors = []
    names = []
    for first in range(0,len(shapes),per_file):
        name = f"V2K14{tag}Shape{first//per_file:03}" if medium else f"V2K14Shape{first//per_file:02}"
        names.append(name)
        block = shapes[first:first+per_file]
        lines = ["module", "public import DistinctCycleLengths.V2MaskCertificate", "",
                 "/-! Four or fewer edge-labelled topologies from the moving affine data. -/",
                 "@[expose] public section", f"namespace DistinctCycleLengths.V2K14Moving.{space}",
                 "open V2MaskGraph", "set_option maxRecDepth 8000", "set_option maxHeartbeats 4000000",""]
        for i, e in enumerate(block, first):
            t, shores, fs, ws = certificate(e)
            descriptors.append(len(ws))
            lines += [f"def spec{i} : Spectrum := ⟨⟨{t}, {literal(e)}⟩, {literal(shores)},",
                      f"  {literal(fs)}, {literal(ws)}⟩",
                      f"def shape{i} : Spectrum.Verified := ⟨spec{i}, by decide +kernel,",
                      "  by decide +kernel, by decide +kernel⟩",""]
        lines += [f"end DistinctCycleLengths.V2K14Moving.{space}",""]
        yield name, "\n".join(lines)
    table_name = f"V2K14{tag}ShapeTable"
    yield table_name, "\n".join(["module", *["public import DistinctCycleLengths."+n for n in names], ""])
    binds = []
    for first in range(0,len(occurrences),128):
        n = first//128
        mod = f"V2K14{tag}RowSpectra{n:02}"
        binds.append(mod)
        rowmod = f"V2K14MovingAffine{n:02}"
        lines = ["module",f"public import DistinctCycleLengths.{rowmod}",
                 "public import DistinctCycleLengths."+table_name,"",
                 "/-! The topology checks refer directly to the previously verified source rows. -/",
                 "@[expose] public section", f"namespace DistinctCycleLengths.V2K14Moving.{space}.{mod}",
                 "open V2MaskGraph V2K14Fixed","set_option maxRecDepth 8000",""]
        parts=[]
        indices=[i for i,e in enumerate(occurrences[first:first+128]) if e]
        for k in range(0,len(indices),8):
            part=f"part{k//8}"
            parts.append(part)
            content=[f"({rowmod}.part{i//8}[{i%8}], shape{index[occurrences[first+i]]})" for i in indices[k:k+8]]
            lines += [f"def {part} : List (AffineRow × Spectrum.Verified) := "+literal(content),
                      f"theorem {part}OK : {part}.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel",
                      f"theorem {part}Size : ({part}.map (fun p => p.2.data.masks.length)).sum = " +
                      f"{sum(descriptors[index[occurrences[first+i]]] for i in indices[k:k+8])} := by decide +kernel",""]
        lines += ["def bindings : List (AffineRow × Spectrum.Verified) := "+(" ++ ".join(parts) or "[]"),
                  "theorem count : bindings.length = "+str(len(indices))+" := by decide",
                  "theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by",
                  "  simp [bindings"+ "".join(","+p+"OK" for p in parts)+"]",
                  "theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = " +
                  str(sum(descriptors[index[occurrences[first+i]]] for i in indices))+" := by",
                  "  norm_num [bindings"+ "".join(","+p+"Size" for p in parts)+"]","",
                  "theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =",
                  f"    (({rowmod}.rows.filter (fun r => {source_pred})).map AffineRow.sourceIndex) := by",
                  "  decide +kernel", "",f"end DistinctCycleLengths.V2K14Moving.{space}.{mod}",""]
        yield mod, "\n".join(lines)
    count=sum(bool(x) for x in occurrences)
    entries=sum(descriptors[index[e]] for e in occurrences if e)
    lines=["module","public import DistinctCycleLengths.V2K14MovingAffine",*["public import DistinctCycleLengths."+n for n in binds],"",
           (f"/-! The complete physical cycle lists for moving affine rows of {lower} through {upper} edges. -/" if medium else "/-! The complete physical cycle lists for every moving affine row of at most 15 edges. -/"),
           "@[expose] public section",f"namespace DistinctCycleLengths.V2K14Moving.{space}",
           "open V2MaskGraph V2K14Fixed Finset MeasureTheory MetricFamily","",
           "def bindings := "+" ++ ".join(s+".bindings" for s in binds),"",
           f"theorem count : bindings.length = {count} := by", "  simp [bindings,"+",".join(s+".count" for s in binds)+"]","",
           f"theorem mask_count : (bindings.map (fun p => p.2.data.masks.length)).sum = {entries} := by",
           "  norm_num [bindings,"+",".join(s+".cycles" for s in binds)+"]","",
           "theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by",
           "  simp [bindings,"+",".join(s+".aligned" for s in binds)+"]","",
           "theorem source_rows : bindings.map (fun p => p.1.sourceIndex) =",
           f"    (rows.filter (fun r => {source_pred})).map AffineRow.sourceIndex := by",
           "  simp [bindings,rows,"+",".join(s+".sourceRows" for s in binds)+"]","",
           "theorem actual_marginals (p : AffineRow × Spectrum.Verified) (member : p ∈ bindings) :",
           "    ∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C) =",
           "    (p.2.data.masks.map (fun w => p.1.band (V2XorCatalogue.decode p.1.edges w))).sum :=",
           "  Spectrum.checked_band_sum (List.all_eq_true.mp aligned p member)","",
           f"end DistinctCycleLengths.V2K14Moving.{space}",""]
    yield f"V2K14Moving{tag}Spectra", "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--medium", action="store_true", help="Use the 16 through 21 edge rows.")
    args = parser.parse_args()
    for name, body in generate(args.archive, args.medium):
        path = HERE / (name+".lean")
        if args.check:
            if path.read_text()!=body:
                raise SystemExit(f"Generated data mismatch in {path}")
        else:
            path.write_text(body)


if __name__=="__main__":
    main()
