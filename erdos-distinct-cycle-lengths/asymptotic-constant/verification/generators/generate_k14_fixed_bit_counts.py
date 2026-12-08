"""Certify endpoint multiplicities on the large fixed graphs of ranks through 17.

On each word of the fundamental cycle space record the vertices in its first
component. A cut with occupied edges on both sides and no crossing edge
discards a disconnected word. The verifier proves that every true cycle is
retained. Two binary weighted sums encode its affine endpoints. All finite
checks are ordinary Lean kernel computations. With no row filter, regenerate
the two source bindings included in the refereeable Lean entry point.
"""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from math import lcm
from zipfile import ZipFile

from generate_k14_fixed_affine import ENTRY as FIXED, tree_layout
from generate_k14_fixed_spectra import fixed_topology
from generate_k14_large_affine import basis, module
from generate_k14_moving_spectra import ENTRY as MOVING, literal, ordered_edges
from generate_residual_packing import ARCHIVE, DIGEST, OUT

SPACE = "DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows"


@cache
def columns_and_tape(edges):
    last, _, generators = basis(edges)
    rank = len(generators)
    cap = (1 << (1 << rank)) - 1
    waves = []
    for i in range(rank):
        half = 1 << i
        waves.append((cap // ((1 << half) + 1)) << half)
    columns = []
    for edge in range(len(edges)):
        value = 0
        for wave, (_, word) in zip(waves, reversed(generators)):
            if word >> edge & 1:
                value ^= wave
        columns.append(value)
    active = [0] * (last + 1)
    for (u, v), column in zip(edges, columns):
        active[u] |= column
        active[v] |= column
    nonempty = 0
    shore = []
    for value in active:
        shore.append(value & ~nonempty)
        nonempty |= value
    while True:
        before = shore.copy()
        for (u, v), column in zip(edges, columns):
            reached = (shore[u] | shore[v]) & column
            shore[u] |= reached
            shore[v] |= reached
        if shore == before:
            break
    inside = outside = crossing = 0
    for (u, v), column in zip(edges, columns):
        inside |= shore[u] & column
        outside |= ~shore[u] & column
        crossing |= (shore[u] ^ shore[v]) & column
    return rank, columns, nonempty & ~(inside & outside & ~crossing)


def distribution(weights, columns, tape):
    field_bits = max(sum(w[i] for w in weights) for i in (0, 1)).bit_length()
    base = 1 << field_bits
    width = 2 * field_bits
    digits = [0] * width
    for (left, right), column in reversed(list(zip(weights, columns))):
        value = left + base * right
        carry = 0
        for i, digit in enumerate(digits):
            x = column if value >> i & 1 else 0
            digits[i] = digit ^ x ^ carry
            carry = (digit & x) | (digit & carry) | (x & carry)
        if carry:
            raise ValueError("Affine sum overflows its radix fields")
    groups = Counter()
    def descend(i, live, code):
        if not live:
            return
        if i < 0:
            left, right = code % base, code // base
            groups[min(left, right), max(left, right)] += live.bit_count()
            return
        descend(i - 1, live & ~digits[i], code)
        descend(i - 1, live & digits[i], code | (1 << i))
    descend(width - 1, tape, 0)
    return base, width, digits, sorted(groups.items())


def sources():
    with ZipFile(ARCHIVE) as z:
        fixed = json.loads(z.read(FIXED))
        moving = {ordered_edges(row) for _, kind, row in json.loads(z.read(MOVING)) if kind == "g"}
    affine = []
    for ident, (_, kind, row) in enumerate(fixed):
        if kind == "dilation":
            n, pairs, left, right = row
            es = [(u, v, Fraction(left), Fraction(right)) for u, v in pairs]
        elif row["kind"] == "affine":
            n = row["vertices"]
            es = [(u, v, Fraction(a), Fraction(b)) for u, v, a, b in row["edges"]]
        else:
            continue
        shape = fixed_topology(n, es)
        tree, extra, _ = tree_layout(n, es)
        order = [i for i, _ in tree] + extra
        den = lcm(*(q.denominator for x in es for q in x[2:]))
        weights = [(int(es[i][2] * den), int(es[i][3] * den)) for i in order]
        affine.append((ident, shape, weights))
    topology_order = lambda e: (len(e), e)
    fixed_only = sorted({shape for _, shape, _ in affine} - moving, key=topology_order)
    large_moving = sorted((s for s in moving if len(s) > 21), key=topology_order)
    refs = {}
    for topologies, ns, prefix in [(fixed_only, "V2K14Fixed.AffineSpectrum", "V2K14FixedBasis"),
                                   (large_moving, "V2K14Moving.LargeSpectra", "V2K14LargeBasis")]:
        for i, shape in enumerate(topologies):
            refs[shape] = (ns, i, f"{prefix}{i//4:02}")
    selected = [(i, source, shape, weights) for i, (source, shape, weights) in enumerate(affine)
                if len(shape) > 21 and len(shape) - max(max(e) for e in shape) <= 17]
    shapes = sorted({s for _, _, s, _ in selected}, key=topology_order)
    return selected, {s: (i, *refs[s]) for i, s in enumerate(shapes)}


def generate(rank_set, source_set):
    selected, shape_refs = sources()
    done = set()
    for i, source, shape, weights in selected:
        rank = len(shape) - max(max(e) for e in shape)
        if rank_set and rank not in rank_set or source_set and source not in source_set:
            continue
        rank, columns, tape = columns_and_tape(shape)
        sh, ns, j, dep = shape_refs[shape]
        # In source 898 a single vertex has degree four. Its word degrees
        # are even, so testing any three of its incident columns suffices.
        correction = source == 898
        target = f"fullTape shape{sh}"
        if correction:
            incidences = [edge for edge, ends in enumerate(shape) if 9 in ends]
            if incidences != [8, 15, 16, 27]:
                raise ValueError("Unexpected four-valent source layout")
            x, y, z = (columns[e] for e in incidences[:3])
            tape ^= tape & x & y & z
            numbers = [f"(RawBasis.column {e} shape{sh}.basis)" for e in incidences[:3]]
            target = f"(let t := fullTape shape{sh}; t ^^^ (t &&& " + " &&& ".join(numbers) + "))"
        graphmod = f"V2K14FixBitShape{sh:03}"
        if sh not in done:
            done.add(sh)
            body = ["open FixedBitSlice", "set_option maxRecDepth 12000", "set_option maxHeartbeats 2000000", f"abbrev shape{sh} := {ns}.data{j}",
                f"def selection{sh} : Nat := {hex(tape)}",
                f"theorem cut{sh} : selection{sh}={target} := by decide +kernel"]
            text = module(["V2FixedBitSource", dep], SPACE, body)
            yield graphmod, text.replace("\n\n@[expose]", "\nimport all Init.Data.Array.DecidableEq\n\n@[expose]")
        base, width, digits, groups = distribution(weights, columns, tape)
        name = f"V2K14FixBitCount{i:03}"
        body = ["open FixedBitSlice V2K14.Ledger", "set_option maxRecDepth 16000",
                "set_option maxHeartbeats 2000000",
                f"def w{i} : List (Nat × Nat) := {literal(weights)}",
                f"def encoded{i} : List Nat := ["+",".join(map(hex,digits))+"]",
                f"theorem code{i} : encoded{i}=weighted {width} (codesOf {base} w{i} shape{sh}) := by decide +kernel",
                f"def groups{i} : List SlotGroup := ["+
                  ",".join(f"⟨({a},{b}),{copies}⟩" for (a,b),copies in groups)+"]",
                f"theorem total{i} : fastCount {rank} selection{sh}={sum(c for _,c in groups)} := by decide +kernel"]
        for k in range(0, len(groups), 32):
            body.extend([f"theorem counts{i}_{k//32} : (((groups{i}.drop {k}).take 32).all",
                         f"    (fastSummary {rank} {base} encoded{i} selection{sh})) = true := by decide +kernel"])
        yield name, module([graphmod, "V2FixedBitFast"], SPACE, body)

        pred = f"(fastSummary {rank} {base} encoded{i} selection{sh})"
        last = 32 * ((len(groups) + 31) // 32)
        lines = ["open FixedBitSlice", "set_option maxRecDepth 16000",
                 f"theorem completeCounts{i} : groups{i}.all {pred} := by",
                 f"  have final : (groups{i}.drop {last}).all {pred} := by decide +kernel"]
        tail = "final"
        for start in reversed(range(0, len(groups), 32)):
            proof = f"part{start//32}"
            lines.append(f"  have {proof} := all_piece groups{i} {pred} {start} 32 counts{i}_{start//32} {tail}")
            tail = proof
        lines.append(f"  exact {tail}")
        lines.extend([f"theorem ordered{i} : orderedKeys {base} groups{i} := by unfold orderedKeys; decide +kernel",
                      f"theorem sizes{i} : (groups{i}.map SlotGroup.copies).sum={sum(c for _,c in groups)} := by decide +kernel"])
        checked = f"V2K14FixBitChecks{i:03}"
        yield checked, module([name, "V2FixedBitSheets"], SPACE, lines)
        rowmod = f"V2K14FixedAffine{i//64:02}"
        row = f"{rowmod}.rows{i%64//8}[{i%8}]"
        physical = f"V2K14FixBitPhysical{i:03}"
        lines = ["open FixedBitSlice V2K14Fixed", "set_option maxRecDepth 16000",
                 f"def bound{i} : CutBinding := ⟨{row},shape{sh},selection{sh},{base},{width},encoded{i},groups{i}⟩",
                 f"theorem boundValid{i} : bound{i}.Valid := by",
                 f"  refine ⟨{ns}.valid{j},{ns}.unique{j},by decide +kernel,by decide +kernel,cut{sh},",
                 f"    by decide +kernel,by decide +kernel,code{i},by decide +kernel,ordered{i},?_,completeCounts{i}⟩",
                 f"  exact total{i}.trans sizes{i}.symm"]
        deps = [checked, rowmod, "V2K14FixedBitBinding"]
        if correction:
            deps.append("V2FixedBitThreeEdges")
            lines = [line.replace("bound835.Valid", "bound835.Covered").replace("cut47,",
                f"(trimmed_masks shape{sh} {ns}.valid{j} {ns}.unique{j} ⟨9,by decide +kernel⟩ ⟨8,by decide +kernel⟩ ⟨15,by decide +kernel⟩ ⟨16,by decide +kernel⟩ (by decide) (by decide) (by decide) "
                "(by unfold hasEnd; decide +kernel) (by unfold hasEnd; decide +kernel) "
                "(by unfold hasEnd; decide +kernel) _ cut47),") for line in lines]
        yield physical, module(deps, SPACE, lines)
        linked = f"V2K14FixBitLink{i:03}"
        lines = [f"theorem traceGroups{i} : groups{i}=Data.trace{i}.groups := by decide +kernel",
                 f"theorem traceAligned{i} : Data.trace{i}.Aligned bound{i}.row := ⟨rfl,rfl,rfl,rfl⟩"]
        yield linked, module([physical, "V2K14FixedBandData"], SPACE, lines)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rank", type=int, action="append", default=[])
    p.add_argument("--source", type=int, action="append", default=[])
    p.add_argument("--all-catalogue-rows", action="store_true",
                   help="generate every large fixed row of rank at most 17")
    p.add_argument("--with-native-links", action="store_true",
                   help="also generate links to the separate row-sweep catalogue")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Unexpected packing archive")
    chosen = set(args.source)
    if not chosen and not args.rank and not args.all_catalogue_rows:
        chosen = {114, 898}
    for name, content in generate(set(args.rank), chosen):
        if name.startswith("V2K14FixBitLink") and not args.with_native_links:
            continue
        path = OUT / (name + ".lean")
        if args.check:
            if path.read_text() != content:
                raise SystemExit(f"Fixed bit certificate mismatch in {name}")
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
