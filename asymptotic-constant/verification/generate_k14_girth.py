"""Generate integer distance witnesses for the true moving affine cycle lengths."""
import argparse
import hashlib
from heapq import heappush, heappop
import json
from math import gcd, lcm
from fractions import Fraction
from zipfile import ZipFile

from generate_k14_fixed_affine import HERE, tree_layout, ENTRY as FIXED_ENTRY, SHA256 as FIXED_SHA
from generate_k14_moving_affine import ENTRY, SHA256, SHARD_SIZE


def potentials(shape, fixed=False, denominator=None):
    """For edge i only the earlier edges of the graph need be Lipschitz."""
    labels = {v: i for i, v in enumerate(sorted({v for a,b,_,_ in shape for v in (a,b)}))}
    n = len(labels)
    edges = [(labels[a], labels[b], lo, hi) for a,b,lo,hi in shape]
    tree, chords, bfs = tree_layout(n, edges)
    order = [edge for edge, _ in tree] + chords
    if fixed:
        den = denominator or lcm(*(c.denominator for _,_,a,b in edges for c in (a,b)))
        edges = [(u,v,int(den*a),int(den*b)) for u,v,a,b in edges]
        common = 1
    else:
        common = gcd(320, *(c for _,_,a,b in edges for c in (a,b)))
        den = 320 // common
    required = (645*den+319)//320
    adjacency = [[] for _ in range(n)]
    result = []
    for edge in order:
        u, v, a, b = edges[edge]
        u, v = bfs[u], bfs[v]
        w = min(a,b)//common
        cut = max(0, required-w)
        d = [cut]*n
        d[u] = 0
        queue = [(0,u)]
        while queue:
            dx,x = heappop(queue)
            if dx == d[x]:
                for y,cost in adjacency[x]:
                    if dx+cost < d[y]:
                        d[y] = dx+cost
                        heappush(queue,(d[y],y))
        if d[v] < cut:
            raise ValueError("short cycle in the actual source row")
        def compact(xs):
            while xs and not xs[-1]:
                xs.pop()
            return "["+",".join(map(str,xs))+"]"
        a, b = compact([cut-x for x in d]), compact(d)
        result.append(min((a,b), key=len))
        adjacency[u].append((v,w))
        adjacency[v].append((u,w))
    return "["+",".join(result)+"]"


def conjunction(proofs):
    term = proofs[0]
    for h in proofs[1:]:
        term = f"⟨{term},{h}⟩"
    return term


def files(archive, fixed=False):
    entry, digest = (FIXED_ENTRY, FIXED_SHA) if fixed else (ENTRY, SHA256)
    with ZipFile(archive) as z:
        raw = z.read(entry)
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("unexpected packing source")
    source = json.loads(raw)
    if fixed:
        table = []
        for _, kind, spec in source:
            if kind == "dilation":
                _, pairs, left, right = spec
                edges = [(a,b,Fraction(left),Fraction(right)) for a,b in pairs]
            elif spec["kind"] == "affine":
                edges = [(a,b,Fraction(x),Fraction(y)) for a,b,x,y in spec["edges"]]
            else:
                continue
            table.append(potentials(edges, True))
    else:
        table = [potentials(spec) for _,kind,spec in source if kind == "g"]
    if len(table) != (896 if fixed else 3106):
        raise ValueError("unexpected row count")
    scope = "V2K14Fixed" if fixed else "V2K14Moving"
    tag = "Fixed" if fixed else "Moving"
    shard = 64 if fixed else SHARD_SIZE
    rows = "affineRows" if fixed else "rows"
    names = []
    for i in range(0,len(table),shard):
        row_module = f"V2K14{tag}Affine{i//shard:02}"
        name = f"V2K14{'Fixed' if fixed else ''}Girth{i//shard:02}"
        names.append((row_module,name))
        lines = ["module", f"public import DistinctCycleLengths.{row_module}",
                 "public import DistinctCycleLengths.V2K14GirthBounds", "", "@[expose] public section",
                 f"namespace DistinctCycleLengths.{scope}.{row_module}", "open V2K14.Girth V2K14Fixed",
                 "set_option maxRecDepth 16000", "set_option maxHeartbeats 6000000", ""]
        chunk = table[i:i+shard]
        header = lines.copy()
        split = (fixed and i//shard >= 4) or (not fixed and i//shard >= 20)
        extra = []
        parts = []
        for j in range(0,len(chunk),8):
            part = f"{'rows' if fixed else 'part'}{j//8}"
            parts.append(part)
            if split and j%16==0:
                lines = header.copy()
            block = chunk[j:j+8]
            lines += [f"private def {part}Table : List (List (List ℕ)) := [", ",\n".join(block) + "]"]
            if split:
                for offset in range(len(block)):
                    lines += [f"private theorem {part}Entry{offset} : checks {part}[{offset}] {part}Table[{offset}] := by decide +kernel"]
                clauses = [f"checks {part}[{q}] {part}Table[{q}]" for q in range(len(block))]
                check = "true"
                for clause in reversed(clauses):
                    check = f"({clause} && {check})"
                lines += [f"private theorem {part}ValidGirth : checkList {part} {part}Table := by",
                          "  change "+check+" = true",
                          "  simp only [" + ",".join(part+f"Entry{q}" for q in range(len(block)))+",Bool.and_self]"]
            else:
                lines += [f"private theorem {part}ValidGirth : checkList {part} {part}Table := by decide +kernel"]
            lines += [f"{'' if split else 'private '}theorem {part}Girth : ∀ r ∈ {part}, ∃ t, checks r t := checkList_sound {part}ValidGirth", ""]
            if split and (j%16==8 or j+8>=len(chunk)):
                subname = name+"Part"+str(j//16)
                extra.append(subname)
                yield subname, "\n".join(lines + [f"end DistinctCycleLengths.{scope}.{row_module}", ""])
        if split:
            lines = ["module", *["public import DistinctCycleLengths."+n for n in extra], *header[3:]]
        lines += ["theorem girth : ∀ r ∈ rows, ∃ t, checks r t := by",
                  "  simp only [rows,List.forall_mem_append]",
                  "  exact " + conjunction([p+"Girth" for p in parts]),
                  "", f"end DistinctCycleLengths.{scope}.{row_module}", ""]
        yield name,"\n".join(lines)
    lines = ["module", f"public import DistinctCycleLengths.V2K14{tag}Affine",
             *["public import DistinctCycleLengths."+name for _,name in names], "",
             "@[expose] public section", f"namespace DistinctCycleLengths.{scope}",
             "open V2K14.Girth MetricFamily MeasureTheory Finset Set", "",
             f"theorem affine_girth : ∀ r ∈ {rows}, ∃ t, checks r t := by",
             f"  simp only [{rows},List.forall_mem_append]",
             "  exact " + conjunction([row+".girth" for row,_ in names]), "",
             f"theorem affine_reservoir_zero : (V2K14Fixed.family {rows}).cycleMeasure (Ioo (4/3) (4/3+1/100)) = 0 :=",
             f"  family_zero {rows} affine_girth", "", f"end DistinctCycleLengths.{scope}", ""]
    yield f"V2K14{tag}Girth","\n".join(lines)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--fixed", action="store_true", help="Use the fixed affine and dilational rows.")
    args=parser.parse_args()
    for name, body in files(args.archive, args.fixed):
        path=HERE/(name+".lean")
        if args.check:
            if path.read_text()!=body:
                raise ValueError(f"generated module differs: {path}")
        else:
            if not path.exists() or path.read_text()!=body:
                path.write_text(body)


if __name__=="__main__":
    main()
