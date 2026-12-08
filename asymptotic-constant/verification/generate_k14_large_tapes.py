"""Generate and certify cycle-selection bitmaps for the large moving topologies."""
import argparse
from hashlib import sha256
import json
from zipfile import ZipFile

from generate_k14_large_affine import ARCHIVE, ENTRY, SHA256, OUT, NAMESPACE, basis, ordered_edges
from generate_k14_moving_spectra import literal


def cycle_words(edges, generators):
    span = [0]
    for _, g in reversed(generators):
        span += [word ^ g for word in span]
    incidence = [0] * (max(max(pair) for pair in edges) + 1)
    for i, (u, v) in enumerate(edges):
        assert u != v
        incidence[u] |= 1 << i
        incidence[v] |= 1 << i
    selected = []
    for i, word in enumerate(span):
        if not word or any((word & around).bit_count() not in (0,2) for around in incidence):
            continue
        remaining = word
        first = (word & -word).bit_length()-1
        start, v = edges[first]
        remaining ^= 1 << first
        while v != start:
            step = remaining & incidence[v]
            assert step and step & (step-1) == 0
            remaining ^= step
            u, w = edges[step.bit_length()-1]
            v = u if v == w else w
        if remaining == 0:
            selected.append(i)
    return span, selected


def columns(m, basis):
    result = []
    for e in range(m):
        col, size = 0, 1
        for _, g in reversed(basis):
            high = col ^ ((1 << size)-1) if g >> e & 1 else col
            col |= high << size
            size *= 2
        result.append(col)
    return result


def generate(index, edges):
    _, _, gens = basis(edges)
    span, indices = cycle_words(edges, gens)
    selected = set(indices)
    tape = sum(1 << i for i in indices)
    cap = (1 << len(span))-1
    tab = columns(len(edges),gens)
    rank = len(gens)
    # Limit the number and size of reductions in one kernel decision.
    leaf_width = 256 if rank >= 13 else 128
    unique = f"Tape{index:03}"
    start = ["module", "public import DistinctCycleLengths.V2RawCube",
             f"public import DistinctCycleLengths.V2K14LargeBasis{index//4:02d}", "",
             "@[expose] public section", f"namespace {NAMESPACE}.{unique}",
             "open RawBasis", "set_option maxRecDepth 30000", "set_option maxHeartbeats 4000000", *(["set_option exponentiation.threshold 20000"] if rank > 9 else []), "",
             f"def bits : Nat := 0x{tape:x}"]
    if rank <= 9:
        start.extend([f"theorem valid : data{index}.tapeOK bits := by decide +kernel", "",
                      f"end {NAMESPACE}.{unique}", ""])
        return "\n".join(start)
    ct = f"0x{cap:x}"
    start += ["private def cap : Nat := "+ct,
              "private def cols : List (Nat × Nat) := [",
              ",\n".join(f"  ({i},0x{v:x})" for i,v in enumerate(tab))+"]",
              f"private theorem cols_eq : table data{index} = cols := by decide +kernel", ""]
    results = {}

    def node(lo, width, depth):
        coords = f"(data{index}.basis.drop {depth})" if depth else f"data{index}.basis"
        key = f"b{depth}_{lo//width}"
        subtape = (tape >> lo) & ((1 << width)-1)
        expr = f"scoreBlock cap cols {coords} {span[lo]} 0x{subtape:x}"
        if width <= leaf_width or not subtape:
            value = 0
            for i in range(lo,lo+width):
                if i not in selected:
                    continue
                rest, match = span[i], cap
                while rest:
                    e = (rest & -rest).bit_length()-1
                    match &= tab[e]
                    rest &= rest-1
                value |= match ^ (1 << i)
            body = "by decide +kernel"
            definition = f"0x{value:x}"
        else:
            half = width//2
            left, right = node(lo,half,depth+1), node(lo+half,half,depth+1)
            value = results[left] | results[right]
            definition = f"{left} ||| {right}"
            g, word = gens[depth]
            body = (f"(score_split cap cols ({g},{word}) (data{index}.basis.drop {depth+1}) "
                    f"{span[lo]} 0x{subtape:x} (by decide)).trans (congrArg₂ (fun x y : Nat => x ||| y) check_{left} check_{right})")
        results[key] = value
        start.extend([f"private def {key} : Nat := {definition}",
                      f"private theorem check_{key} : {expr} = {key} := {body}", ""])
        return key

    top = node(0,len(span),0)
    assert results[top] == cap ^ (tape | 1)
    start.extend([f"theorem valid : data{index}.tapeOK bits := ",
                  f"  tape_of_score data{index} bits cap {top} cols (by decide +kernel) cols_eq",
                  f"    check_{top} (by decide +kernel)", "", f"end {NAMESPACE}.{unique}", ""])
    return "\n".join(start).replace(" := \n"," :=\n")


def split_modules(index, text, rank):
    """Limit retained kernel terms when a large bitmap has many subcubes."""
    main = f"V2K14LargeTape{index:03}"
    if rank < 12:
        yield main, text
        return
    namespace = f"{NAMESPACE}.Tape{index:03}"
    prefix, nodes = text.split("\nprivate def b", 1)
    chunks = ("private def b"+nodes).split("\n\n")
    last = next(j for j, block in enumerate(chunks) if block.startswith("theorem valid"))
    nodes, final = chunks[:last], "\n\n".join(chunks[last:])
    parent = main+"Base"
    yield parent, prefix.replace("private ", "") + f"\n\nend {namespace}\n"
    blocksize = 6 if rank >= 14 else 10
    for i in range(0,len(nodes),blocksize):
        name = main+f"Part{i//blocksize:02}"
        body="\n\n".join(nodes[i:i+blocksize]).replace("private ", "")
        yield name, f"module\npublic import DistinctCycleLengths.{parent}\n\n@[expose] public section\nnamespace {namespace}\nopen RawBasis\nset_option maxRecDepth 30000\nset_option maxHeartbeats 4000000\nset_option exponentiation.threshold 20000\n\n{body}\n\nend {namespace}\n"
        parent=name
    yield main, f"module\npublic import DistinctCycleLengths.{parent}\n\n@[expose] public section\nnamespace {namespace}\nopen RawBasis\n\n"+final


def all_shapes():
    with ZipFile(ARCHIVE) as z:
        raw=z.read(ENTRY)
    if sha256(raw).hexdigest()!=SHA256:
        raise ValueError("Unexpected moving-row source")
    shapes={ordered_edges(r) for _,kind,r in json.loads(raw) if kind=="g" and len(r)>21}
    return sorted(shapes,key=lambda e:(len(e),e))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first",type=int,default=0)
    parser.add_argument("--stop",type=int)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    shapes=all_shapes()
    for i in range(args.first, len(shapes) if args.stop is None else args.stop):
        body=generate(i,shapes[i])
        for name,text in split_modules(i,body,len(basis(shapes[i])[2])):
            path=OUT/(name+".lean")
            if args.check:
                if text!=path.read_text():raise SystemExit(f"Different spectrum file: {path}")
            else:
                path.write_text(text)
