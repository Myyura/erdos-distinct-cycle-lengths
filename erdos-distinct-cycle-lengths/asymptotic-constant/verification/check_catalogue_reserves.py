"""Check Appendix C cycle loads, all binary characters and entropy reserves.

For a connected graph, restriction to the edges outside a spanning tree
identifies the even subgraphs with F_2^r. Thus its nonzero characters
are exactly the nonzero dot products on these r coordinates. The Walsh
transform computes all signed sums of cycle weights simultaneously.

The lower entropy score uses only integer and rational arithmetic.
Linear interpolation of lower bounds on log_2 between adjacent mesh
points is a lower bound by concavity. The exceptional graph J uses its rank-nine atlas record; the named
wheels use the second state from the explicit C8 table.
"""
from collections import defaultdict
from fractions import Fraction
from io import BytesIO
from functools import cache
from hashlib import sha256
from math import lcm
import ast
import base64
import gzip
import json
import struct
import sys
from pathlib import Path
import zipfile
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent / "generators"))
from generate_c8_diagrams import COMPACT_SHA, HERE, low_rank_rows

MESH = 2048
SCALE = 10**12
GAIN = Fraction(46964, 10**6)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def log_interval(x):
    """Integrate the first 20 terms of 2/(1-z²) and bound its tail."""
    z = (x - 1) / (x + 1)
    square = z * z
    power = z
    lower = Fraction(0)
    for j in range(20):
        lower += 2 * power / (2*j + 1)
        power *= square
    return lower, lower + 2 * power / (41 * (1-square))


LOG_TWO_UPPER = log_interval(Fraction(2))[1]


@cache
def knot(j):
    if j == 2*MESH:
        return SCALE
    lower = log_interval(Fraction(j, MESH))[0] / LOG_TWO_UPPER
    return lower.numerator * SCALE // lower.denominator


def entropy_numerator(num, den):
    """Lower bound on (6000 * SCALE * den) times F(num/den)."""
    k = den.bit_length() - num.bit_length()
    if (num << k) > den:
        k -= 1
    normal = num << k
    index, rem = divmod(MESH * den, normal)
    require(MESH <= index < 2*MESH, "logarithm outside the normalized interval")
    left = knot(index)
    # 8/3-kappa=10903/6000, kappa=5097/6000.
    base = num * (10903*SCALE + 5097*(k*SCALE + left))
    return base + (5097*(knot(index + 1)-left)*rem // (1 << k))


def chord_indices(edges, n):
    parent = list(range(n))

    def root(v):
        while v != parent[v]:
            v = parent[v]
        return v

    chords = []
    for i, (v, w) in enumerate(edges):
        a, b = root(v), root(w)
        if a == b:
            chords.append(i)
        else:
            parent[a] = b
    require(len(chords) == len(edges) - n + 1, "graph is disconnected")
    return chords


def cycle_edges(mask, edges):
    require(0 < mask < 1 << len(edges), "invalid edge mask")
    ids = []
    adjacent = defaultdict(list)
    bits = mask
    while bits:
        low = bits & -bits
        edge = low.bit_length() - 1
        bits -= low
        ids.append(edge)
        v, w = edges[edge]
        adjacent[v].append(w)
        adjacent[w].append(v)
    require(all(len(neighbors) == 2 for neighbors in adjacent.values()), "cycle degree")
    first = next(iter(adjacent))
    previous, vertex = first, adjacent[first][0]
    length = 1
    while vertex != first:
        a, b = adjacent[vertex]
        previous, vertex = vertex, b if a == previous else a
        length += 1
    require(length == len(ids), "disconnected cycle support")
    return ids


def minimum_odd_numerator(counts):
    """Return the least odd-character weight; entries use one denominator."""
    signed = counts.copy()
    step = 1
    while step < len(signed):
        for start in range(0, len(signed), 2*step):
            for i in range(start, start + step):
                left, right = signed[i], signed[i+step]
                signed[i], signed[i+step] = left + right, left - right
        step *= 2
    least = signed[0] - max(signed[1:])
    require(least % 2 == 0, "odd-load parity")
    return least // 2


def evaluate(edges, den, rows):
    n = 1 + max(map(max, edges))
    m = len(edges)
    rank = m - n + 1
    require(den > 0, "zero denominator")
    require(all(v != w for v, w in edges) and len({tuple(sorted(e)) for e in edges}) == m,
            "expected a simple graph")
    chords = chord_indices(edges, n)
    counts = [0] * (1 << rank)
    loads = [0] * m
    seen = set()
    score = 0
    for mask, num in rows:
        require(mask not in seen and 0 <= 2*num <= den, "duplicate cycle or wrong cap")
        seen.add(mask)
        for edge in cycle_edges(mask, edges):
            loads[edge] += num
        coord = sum(((mask >> e) & 1) << i for i, e in enumerate(chords))
        counts[coord] += num
        if num:
            score += entropy_numerator(num, den)
    require(loads == [den]*m, "physical edge load")
    odd = minimum_odd_numerator(counts)
    require(odd >= den, "nonzero character below unit load")
    guarantee = Fraction(score, den*6000*SCALE) - Fraction(12000*rank + 1097*(rank-2), 6000)
    return rank, Fraction(odd, den), guarantee


def j_source(archive, edges, masks):
    """Recover the signed three-cycle edge corrections for row (15,77)."""
    source_digest = "76ddaca383fb57c41a817058fca532b8da233e9355c9e0c819373d5643530266"
    with zipfile.ZipFile(archive) as bundle:
        replay = bundle.read("two-state-certificate/kernel-replay.pyz")
    with zipfile.ZipFile(BytesIO(replay)) as inner:
        source = inner.read("raw/" + source_digest)
    require(sha256(source).hexdigest() == source_digest, "unexpected rank-nine source")
    # Read the stored bytes without executing the archived program.
    packets = ast.literal_eval(source.split(b"MAN=", 1)[1].splitlines()[0].decode())
    key = "k15_00000.z"
    _, n, start, stop, digest = next(packet for packet in packets if packet[0] == key)
    encoded = source.split(f"'{key}':b'".encode(), 1)[1].split(b"'", 1)[0]
    raw = zlib.decompress(base64.b64decode(encoded, validate=True))
    require(sha256(raw).hexdigest() == digest and start <= 77 < stop, "rank-nine packet mismatch")
    m = n + 8
    edge_bytes = (n*(n-1)//2 + 7)//8
    factors = struct.Struct("<" + "I"*m + "Q")
    stride = edge_bytes + factors.size + (18*m+7)//8
    require(len(raw) == stride*(stop-start), "incomplete rank-nine packet")
    pos = (77-start)*stride
    bits = int.from_bytes(raw[pos:pos+edge_bytes], "little")
    actual = [(u, v) for u in range(n) for v in range(u+1, n) if bits >> (v*(v-1)//2+u) & 1]
    require(actual == list(map(tuple, edges)), "J physical edge order")
    z = factors.unpack_from(raw, pos + edge_bytes)[:-1]
    corrections = int.from_bytes(raw[pos+edge_bytes+factors.size:pos+stride], "little")
    masks = sorted(masks)
    index = {mask: i for i, mask in enumerate(masks)}
    counts, loads = [], [0]*m
    for mask in masks:
        weight = 1639349543
        ids = cycle_edges(mask, edges)
        for e in ids:
            weight = weight*z[e]//10000000
        for e in ids:
            loads[e] += weight
        counts.append(2*weight)
    for e, load in enumerate(loads):
        a, b = corrections & 511, corrections >> 9 & 511
        corrections >>= 18
        require(masks[a] & masks[b] == 1 << e, "J correction pair")
        c = index[masks[a] ^ masks[b]]
        adjustment = 10**9 - load
        counts[a] += adjustment
        counts[b] += adjustment
        counts[c] -= adjustment
    return edges, 2*10**9, list(zip(masks, counts, strict=True))


def exceptions(data, use_atlas=True):
    atoms = [Fraction(row[2]) for row in data["atoms"]]
    for index, edges, masks, selections, changes in data["records"]:
        if index < 8032:
            continue
        if index == 8032 and use_atlas:
            yield index, *j_source(HERE/"inputs/two-state-certificate.zip", edges, masks)
            continue
        weights = [atoms[s] for s in selections]
        for row, atom, share in changes:
            weights[row] += Fraction(share) * (atoms[atom] - atoms[selections[row]])
        den = lcm(*(w.denominator for w in weights))
        yield index, edges, den, list(zip(masks, [int(w*den) for w in weights], strict=True))


def main():
    low = low_rank_rows(HERE/"inputs/two-state-certificate.zip")
    packed = gzip.decompress((HERE/"inputs/c8-explicit.json.gz").read_bytes())
    require(sha256(packed).hexdigest() == COMPACT_SHA, "unexpected explicit C8 data")
    data = json.loads(packed)
    for i, edges, *_ in data["records"]:
        if i < len(low):
            require(edges == low[i][0], f"physical edge order differs at catalogue row {i}")
    results = defaultdict(list)
    for i, (edges, den, rows) in enumerate(low):
        rank, odd, reserve = evaluate(edges, den, rows)
        require(reserve >= (rank-2)*GAIN, f"positive reserve too small at catalogue row {i}")
        results[rank].append((odd, reserve))
    for rank, count in enumerate((1, 2, 8, 49, 484, 7488), 3):
        group = results[rank]
        require(len(group) == count, f"incorrect rank-{rank} count")
        print(f"rank {rank}: {count} graphs, odd load >= {min(x for x,_ in group)}, "
              f"reserve >= {int(min(y for _,y in group)*10**9)}/1000000000")
    named = list(exceptions(data))
    require([i for i, *_ in named] == [8032, 8033, 8034, 8035], "incorrect exceptional catalogue")
    _, edges, den, rows = next(exceptions(data, use_atlas=False))
    _, odd, reserve = evaluate(edges, den, rows)
    require(reserve >= 0, "negative reserve on J in the second C8 state")
    print(f"J (8032, second C8 state): odd load >= {odd}, reserve >= {int(reserve*10**9)}/1000000000")
    for (i, edges, den, rows), name in zip(named, ("J", "W9", "W10", "W11"), strict=True):
        _, odd, reserve = evaluate(edges, den, rows)
        require(reserve >= (7*GAIN if name == "J" else 0), f"reserve too small on {name}")
        label = f"{i}, rank-nine atlas" if name == "J" else str(i)
        print(f"{name} ({label}): odd load >= {odd}, reserve >= {int(reserve*10**9)}/1000000000")


if __name__ == "__main__":
    main()
