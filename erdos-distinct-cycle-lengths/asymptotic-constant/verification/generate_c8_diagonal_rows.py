"""Generate rational interpolations and entropy corrections on physical diagonal catalogue graphs.

The default covers the low-rank prefix and both additional wheel entries.
--start and --stop select another half-open interval of diagonal positions.
Each exported row is a proposal until its Lean module builds successfully.
"""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
import gzip
import json
from pathlib import Path
import zipfile

from generate_c8_diagrams import HERE, catalogue_partition, encode
from generate_c8_kernels import module, qr, rep, walk

OUT = HERE.parent / "lean/DistinctCycleLengths"


def blend(t, x, y):
    return tuple(t * a + (1-t) * b for a, b in zip(x, y))


def hull(atoms, mu):
    def label(i, j, t):
        values = blend(t, atoms[i], atoms[j])
        assert values[0] == values[2]
        height = mu * values[1] + (1-mu) * values[3]
        code = f"(.atom {i})" if i == j else f"(.blend {rep(t)} (.atom {i}) (.atom {j}))"
        return (values[0], height, code, values)

    candidates = [label(i, i, F(1)) for i,a in enumerate(atoms) if a[0] == a[2]]
    for i,a in enumerate(atoms):
        if a[0] <= a[2]:
            continue
        for j,b in enumerate(atoms):
            if b[0] < b[2]:
                diff = a[0]-a[2]
                other = b[2]-b[0]
                candidates.append(label(i, j, other / (diff+other)))
    best = {}
    for point in candidates:
        if point[0] not in best or point[1] > best[point[0]][1]:
            best[point[0]] = point
    chain = []
    for current in sorted(best.values()):
        while len(chain) > 1:
            x,h = chain[-2][:2]
            y,k = chain[-1][:2]
            z,v = current[:2]
            if (k-h)*(z-y) > (v-k)*(y-x):
                break
            chain.pop()
        chain.append(current)
    assert len(chain) == 23
    return chain


def generate(out, position, index, data, points, mu):
    edges, den, weights = data
    packed = int(encode(index, edges)[::-1], 16)
    n = 1 + max(max(edge) for edge in edges)
    m = len(edges)
    xs = [point[0] for point in points]
    target = 2 * (m - n + 1)
    counts = Counter(F(numerator, den) for _, numerator in weights if numerator)
    choices = {}
    improvements = []
    score = F(0)
    with localcontext() as ctx:
        ctx.prec = 65
        for w, count in counts.items():
            j = bisect_left(xs, w)
            left, right = points[j-1], points[j]
            t = (right[0]-w)/(right[0]-left[0])
            code = f"(.blend {rep(t)} {left[2]} {right[2]})"
            values = blend(t, left[3], right[3])
            assert values[0] == values[2] == w
            weighted = mu * values[1] + (1-mu) * values[3]
            choices[w] = code, values
            score += count * weighted
            v = Decimal(w.numerator) / w.denominator
            intercept = v * (Decimal(1557)/1699 * (Decimal(8)/3 - Decimal(1699)/2000)
                             - Decimal(1557)/2000 * v.ln()/Decimal(2).ln())
            safe = F(int(intercept * Decimal(10)**12), 10**12)
            if safe > weighted:
                improvements.append((count * (safe - weighted), w, safe))
    extra = []
    for gain, w, safe in sorted(improvements, reverse=True):
        if score >= target:
            break
        idx = 137 + len(extra)
        choices[w] = f"(.atom {idx})", (w, safe, w, safe)
        extra.append((w, safe))
        score += gain
    if score < target:
        raise ValueError(f"directed rational score below target on row {index}")
    rows = []
    for mask, numerator in weights:
        if not numerator:
            continue
        code, values = choices[F(numerator, den)]
        ids, v, steps = walk(edges, mask)
        eset = "{" + ",".join(map(str, ids)) + "}"
        path = "[" + ",".join(f"({e},{z})" for e,z in steps) + "]"
        rows.append(f"⟨{eset},{v},{path},{code},{qr(values)}⟩")
    prefix = ""
    palette, valid = "lookup", "lookup_valid"
    if extra:
        palette, valid = f"diagonalPalette{index}", f"diagonalPaletteValid{index}"
        prefix += f"def {palette} : ℕ → QR\n"
        for k, (w, h) in enumerate(extra, 137):
            prefix += f"  | {k} => {qr((w,h,w,h))}\n"
        prefix += "  | k => lookup k\n"
        prefix += f"theorem {valid} (k : ℕ) : Usable (pairOf ({palette} k)) := by\n"
        for k, (w, h) in enumerate(extra, 137):
            shift = 0
            while 2**shift * w < 1:
                shift += 1
            prefix += f"  by_cases h{k} : k={k}\n  · subst k\n"
            prefix += f"    change Usable (pairOf {qr((w,h,w,h))})\n"
            prefix += f"    rw [show pairOf {qr((w,h,w,h))} = (fun _ => ({rep(w)},{rep(h)})) "
            prefix += "from funext (fun s => by cases s <;> rfl)]\n"
            prefix += f"    exact entropy_test_sound (shift := {shift}) (by decide +kernel)\n"
        tests = ",".join(f"h{k}" for k in range(137,137+len(extra)))
        prefix += f"  simpa [{palette},{tests}] using lookup_valid k\n"
    body = prefix + f"def dx{index} : Fin {len(rows)} → KRow {m} {n} := fun i => #v[\n  "
    body += ",\n  ".join(rows) + "][i]\n\n"
    body += f"theorem diagonalPaid{index} : (diagonalDiagram {position}).paid := by\n"
    body += f"  have original : diagonalPackedRow {position} = {packed} := by decide +kernel\n"
    body += f"  rw [diagonalDiagram,original]\n"
    body += f"  apply diagonalCheck_sound _ {palette} {valid} dx{index}\n"
    body += "  decide +kernel\n"
    body = "set_option maxRecDepth 64000\nset_option maxHeartbeats 8000000\n" + body
    module(out, f"V2DiagonalPaid{index:04d}", ["V2AtomPalette","V2DiagonalCheck","V2DiagonalDiagrams"], body)


def prefix(out, rows, stop):
    names = [f"V2DiagonalPaid{index:04d}" for index, _ in rows[:stop]]
    proof = (
        f"def diagonalCheckedCount : ℕ := {stop}\n\n"
        "theorem diagonalPrefixPaid (j : Fin 8000) (small : j.val < diagonalCheckedCount) :\n"
        "    (diagonalDiagram j).paid := by\n"
        f"  have initial (k : Fin {stop}) : (diagonalDiagram ⟨k.val, by omega⟩).paid := by\n"
        f"    fin_cases k\n"
    )
    for index, _ in rows[:stop]:
        proof += f"    · exact diagonalPaid{index}\n"
    proof += "  exact initial ⟨j.val,small⟩\n"
    module(out, "V2DiagonalPrefix", names, proof)


def small_wheel_module(out, rows, explicit):
    entries = {index: (edge_list, f"Kernels.g{index}", f"Kernels.graph{index}_paid", "")
               for index, edge_list, _, _, _ in explicit}
    for position, (index, record) in enumerate(rows):
        if index not in {8, 45, 201, 2877}:
            continue
        edge_list = record[0]
        encoded = int(encode(index, edge_list)[::-1], 16)
        graph = f"(Kernels.kernelFromPacked {encoded}).graph"
        proof = (f"  have row : Kernels.diagonalPackedRow {position} = {encoded} := by decide +kernel\n"
                 f"  have rowPaid : (Kernels.kernelFromPacked {encoded}).paid := by\n"
                 f"    simpa only [Kernels.diagonalDiagram,row] using Kernels.diagonalPaid{index}\n")
        entries[index] = (edge_list, graph, "rowPaid", proof)
    # The API's W_j has a j-vertex rim; rotate the smallest rim vertex
    # to zero and follow the smaller of its two rim neighbours first.
    wheels = [0, 2, 8, 45, 201, 2877, 8033, 8034, 8035]
    body = ""
    imports = ["V2KernelWheelPayment"]
    for n,index in enumerate(wheels, 3):
        es, graph, source, setup = entries[index]
        imports.append(f"V2DiagonalPaid{index:04d}" if setup else f"V2PaidKernel{index:04d}")
        near = defaultdict(set)
        for a,b in es:
            near[a].add(b)
            near[b].add(a)
        hub = max(near, key=lambda v: (len(near[v]), v))
        assert len(near[hub]) == n
        rim = [min(near.keys() - {hub})]
        rim.append(min(near[rim[0]] - {hub}))
        while len(rim) < n:
            nxt, = near[rim[-1]] - {hub, rim[-2]}
            assert nxt not in rim
            rim.append(nxt)
        assert rim[0] in near[rim[-1]]
        vertices = ["none" if v == hub else f"some {rim.index(v)}" for v in range(n + 1)]
        tags = []
        for a,b in es:
            if hub in (a,b):
                tags.append(f"Sum.inr {rim.index(b if a == hub else a)}")
            else:
                u,v = rim.index(a),rim.index(b)
                start = u if (u+1) % n == v else v
                assert {start, (start+1)%n} == {u,v}
                tags.append(f"Sum.inl {start}")
        payment_statement = f"theorem wheel{n} : Coverage (Wheel.graph {n}) stateMass kernelPaying := by\n"
        exported_iso = n in (9, 10, 11)
        if exported_iso:
            body += f"def wheel{n}Iso : Relabelling {graph} (Wheel.graph {n}) := by\n"
        else:
            body += payment_statement + setup
        body += f"  let edge (i : Fin {2*n}) : ZMod {n} ⊕ ZMod {n} := #v[" + ",".join(tags) + "][i]\n"
        body += f"  let vertex (v : Fin {n+1}) : Option (ZMod {n}) := #v[" + ",".join(vertices) + "][v]\n"
        body += "  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩\n"
        body += "  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩\n"
        if exported_iso:
            body += "  exact {\n"
        else:
            body += f"  let matchGraph : Relabelling {graph} (Wheel.graph {n}) := {{\n"
        body += f"    edge := Equiv.ofBijective edge edgeBij,\n"
        body += f"    vert := Equiv.ofBijective vertex vertBij,\n"
        body += f"    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex ({graph} e)) (Wheel.graph {n} (edge e)); unfold RigidApex.SameEnds; decide +kernel }}\n"
        if exported_iso:
            body += "\n" + payment_statement + f"  exact wheel{n}Iso.coverage {source}\n\n"
        else:
            body += f"  exact matchGraph.coverage {source}\n\n"
    body += "theorem wheel_all {n : ℕ} [NeZero n] (large : 3 ≤ n) : Coverage (Wheel.graph n) stateMass kernelPaying := by\n"
    body += "  by_cases tail : 12 ≤ n\n  · exact Wheel.covered tail\n"
    body += "  have upper : n ≤ 11 := by omega\n  interval_cases n\n"
    body += "".join(f"  · exact wheel{i}\n" for i in range(3,12))
    module(out, "V2SmallWheels", imports, body)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--start", type=int, default=0)
    cli.add_argument("--stop", type=int, default=53)
    cli.add_argument("--prefix", action="store_true", help="also emit the aggregator for [0,stop)")
    cli.add_argument("--out", type=Path, default=OUT)
    cli.add_argument("--archive", type=Path, default=HERE/"inputs/two-state-certificate.zip")
    args = cli.parse_args()
    compact = HERE/"inputs/c8-explicit.json.gz"
    rows = catalogue_partition(args.archive, compact)
    atoms = [tuple(map(F, p)) for p in json.loads(gzip.decompress(compact.read_bytes()))["atoms"]]
    with zipfile.ZipFile(args.archive) as bundle:
        mu = F(json.loads(bundle.read("two-state-certificate/parameters.json"))["z"][10])
    points = hull(atoms, mu)
    if not 0 <= args.start <= args.stop <= len(rows):
        raise ValueError("invalid half-open diagonal index interval")
    for j, (index, data) in enumerate(rows[args.start:args.stop], args.start):
        generate(args.out, j, index, data, points, mu)
    if args.prefix or (args.start == 0 and args.stop == 53):
        prefix(args.out, rows, args.stop)
    if args.start == 0 and args.stop == 53:
        for position in (194, 2870):
            index, data = rows[position]
            generate(args.out, position, index, data, points, mu)
        explicit = json.loads(gzip.decompress(compact.read_bytes()))["records"]
        small_wheel_module(args.out, rows, explicit)


if __name__ == "__main__":
    main()
