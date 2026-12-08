"""Exact marginal cycle densities for the fixed metric graph laws."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod, isqrt, lcm
from pathlib import Path
import json
import sys

# Exact certificates may legitimately contain rational numerators exceeding
# Python 3.11's default decimal-conversion digit limit.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

if not __debug__:
    raise RuntimeError("Run Python without -O: every check is an assertion.")

HERE = Path(__file__).resolve().parent
SUPPORT_LOW, SUPPORT_HIGH = 2, 37      # support of the base density h
TRUNCATION_T = 48                      # networks with g >= T are omitted
STRICT_LOWER = None


# ---------------------------------------------------------------- graphs
def adjacency(n, pairs):
    adj = [[] for _ in range(n)]
    for e, (u, v) in enumerate(pairs):
        assert 0 <= u < n and 0 <= v < n
        adj[u].append((v, e))
        adj[v].append((u, e))
    return adj


def is_connected(n, adj):
    seen, todo = {0}, [0]
    for u in todo:
        for v, _ in adj[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return len(seen) == n


_TYPE_HIST_CACHE = {}
_SIZE_PROFILE_CACHE = {}
_JOIN_CHECKED = set()


def cycle_type_histogram(n, pairs, tids, num_types):
    """Exact histogram of simple-cycle edge-type multiplicity vectors.

    Each loop is counted once by itself. Every nonloop simple cycle has a
    unique minimum vertex s
    and two distinct edges incident to s; orienting it from s along the smaller
    edge index and returning via the larger edge index (first_e < last_e)
    visits each simple cycle (including 2-cycles on parallel edges) once.
    Counts per edge type are bit-packed at 6 bits/type (valid for n < 64).
    """
    assert type(n) is int and 1 <= n < 64
    assert len(pairs) == len(tids) and type(num_types) is int and num_types >= 1
    assert all(type(t) is int and 0 <= t < num_types for t in tids)
    key = (n, pairs, tids, num_types)
    cached = _TYPE_HIST_CACHE.get(key)
    if cached is not None:
        return cached
    shifts = [1 << (6 * t) for t in tids]
    adj = [[] for _ in range(n)]
    packed = Counter()
    for e, ((u, v), sh) in enumerate(zip(pairs, shifts)):
        assert 0 <= u < n and 0 <= v < n
        if u == v:
            packed[sh] += 1  # A loop is one simple cycle by itself.
        else:
            adj[u].append((v, e, sh))
            adj[v].append((u, e, sh))
    for s in range(n):
        for first_v, first_e, first_shift in adj[s]:
            if first_v <= s:
                continue
            # Every future closing edge must be larger than first_e and
            # end at an unvisited neighbor of s. Count closures at the
            # current endpoint before pruning when no such neighbor is
            # left. Parallel closing edges retain their distinct shifts.
            closing = [[] for _ in range(n)]
            closing_mask = 0
            for last_v, last_e, last_shift in adj[s]:
                if last_v > s and last_e > first_e:
                    closing[last_v].append(last_shift)
                    closing_mask |= 1 << last_v
            if not closing_mask:
                continue

            def walk(u, seen, acc):
                for last_shift in closing[u]:
                    packed[acc+last_shift] += 1
                if not (closing_mask & ~seen):
                    return
                for v, _, sh in adj[u]:
                    if v > s and not (seen & (1 << v)):
                        walk(v, seen | (1 << v), acc+sh)

            walk(first_v, (1 << s) | (1 << first_v), first_shift)
    result = tuple(
        (tuple((code >> (6 * t)) & 63 for t in range(num_types)), mult)
        for code, mult in packed.items()
    )
    _TYPE_HIST_CACHE[key] = result
    return result


def size_profile(n, pairs):
    key = (n, pairs)
    cached = _SIZE_PROFILE_CACHE.get(key)
    if cached is not None:
        return cached
    hist = cycle_type_histogram(n, pairs, (0,) * len(pairs), 1)
    prof = Counter({vec[0]: mult for vec, mult in hist})
    _SIZE_PROFILE_CACHE[key] = prof
    return prof


def count_paths(adj, s, t, allowed):
    """Number of simple s-t paths using only edges in `allowed`."""
    total = 0

    def dfs(u, seen):
        nonlocal total
        if u == t:
            total += 1
            return
        for v, e in adj[u]:
            if e in allowed and not (seen & (1 << v)):
                dfs(v, seen | (1 << v))

    dfs(s, 1 << s)
    return total


def generalized_petersen(n, k):
    pairs = [(i, (i + 1) % n) for i in range(n)]
    pairs += [(i, n + i) for i in range(n)]
    pairs += [(n + i, n + (i + k) % n) for i in range(n)]
    return 2 * n, tuple(tuple(sorted(p)) for p in pairs)


def lcf(n, jumps):
    pairs = {tuple(sorted((i, (i + 1) % n))) for i in range(n)}
    pairs |= {tuple(sorted((i, (i + jumps[i % len(jumps)]) % n))) for i in range(n)}
    return n, tuple(sorted(pairs))


STANDARD_GRAPHS = {
    "r6:petersen": generalized_petersen(5, 2),
    "r6:heawood": lcf(14, [5, -5]),
    "r6:mobius8": lcf(8, [4]),
}


# ---------------------------------------------------------------- rows
def add_interval(jumps, lo, hi, density, ceiling_denominator=None, multiplicity=1):
    assert SUPPORT_LOW <= lo < hi <= SUPPORT_HIGH and density > 0
    if ceiling_denominator is not None:
        assert type(ceiling_denominator) is int and ceiling_denominator > 0
        assert type(multiplicity) is int and multiplicity > 0
        # Round the density of each individual cycle upward. Integer
        # multiplicity is applied afterward, preserving a common denominator.
        scaled = F(density) * ceiling_denominator / multiplicity
        numerator = (scaled.numerator + scaled.denominator - 1) // scaled.denominator
        density = F(multiplicity * numerator, ceiling_denominator)
    jumps[lo] += density
    jumps[hi] -= density


def check_bundle(row, pairs, lo, hi, endpoint_hist):
    """Parallel bundles in series closed by one return edge (0, J)."""
    stations, closing = row["bundle"]["stations"], row["bundle"]["closing"]
    J = len(stations)
    expect = Counter()
    arm = []
    for t, k in enumerate(stations):
        ids = [e for e, p in enumerate(pairs) if p == (t, t + 1)][:k]
        assert len(ids) == k >= 2 and len({(lo[e], hi[e]) for e in ids}) == 1
        arm.append(ids[0])
        expect[2 * lo[ids[0]], 2 * hi[ids[0]]] += comb(k, 2)
    if closing:
        c = len(pairs) - 1
        assert pairs[c] == (0, J) and len(pairs) == sum(stations) + 1
        expect[lo[c] + sum(lo[e] for e in arm), hi[c] + sum(hi[e] for e in arm)] += prod(stations)
    else:
        assert J == 1 and len(pairs) == stations[0]
    assert endpoint_hist == expect, "bundle/chain formula disagrees with enumeration"


def check_join(row, n, pairs):
    """Three-port join: crossing cycles = products of terminal paths."""
    side = tuple(row["join"]["side"])
    key = (n, pairs, side)
    if key in _JOIN_CHECKED:
        return
    match = [e for e, s in enumerate(side) if s == 0]
    assert len(match) == 3 and len(side) == len(pairs)
    match_idx = {e: i for i, e in enumerate(match)}
    adj = adjacency(n, pairs)
    left = {e for e, s in enumerate(side) if s < 0}
    right = {e for e, s in enumerate(side) if s > 0}
    lside = {x for e in left for x in pairs[e]}
    ends = [sorted(pairs[e], key=lambda x: x not in lside) for e in match]
    by_pair = Counter()
    for s in range(n):
        def walk(u, seen, first_e, mask):
            for v, e in adj[u]:
                nmask = mask | (1 << match_idx[e]) if e in match_idx else mask
                if v == s:
                    if first_e < e:
                        cnt = nmask.bit_count()
                        assert cnt in (0, 2)
                        if cnt == 2:
                            by_pair[nmask] += 1
                elif v > s and not (seen & (1 << v)):
                    walk(v, seen | (1 << v), first_e, nmask)
        for v, e in adj[s]:
            if v > s:
                m0 = 1 << match_idx[e] if e in match_idx else 0
                walk(v, (1 << s) | (1 << v), e, m0)
    for i, j in combinations(range(3), 2):
        product = (count_paths(adj, ends[i][0], ends[j][0], left)
                   * count_paths(adj, ends[i][1], ends[j][1], right))
        assert by_pair[(1 << i) | (1 << j)] == product, "3-port path-product formula fails"
    _JOIN_CHECKED.add(key)


def affine_row(row):
    """Return (rank, cost, jumps) of one affine row from its edge list."""
    n = row["vertices"]
    pairs = tuple(tuple(sorted((u, v))) for u, v, _, _ in row["edges"])
    lo = [F(a) for _, _, a, _ in row["edges"]]
    hi = [F(b) for _, _, _, b in row["edges"]]
    assert all(a >= 0 and b >= 0 and max(a, b) > 0 for a, b in zip(lo, hi))
    adj = adjacency(n, pairs)
    assert is_connected(n, adj)
    rank = len(pairs) - n + 1
    cost = sum(lo + hi) / 2

    wt_index = {}
    tids = []
    wt_lo = []
    wt_hi = []
    for a, b in zip(lo, hi):
        key = (a, b)
        idx = wt_index.get(key)
        if idx is None:
            idx = len(wt_lo)
            wt_index[key] = idx
            wt_lo.append(a)
            wt_hi.append(b)
        tids.append(idx)
    tids = tuple(tids)
    type_hist = cycle_type_histogram(n, pairs, tids, len(wt_lo))

    # Each cycle endpoint is an integer dot product on one common grid.
    # Keep endpoint pairs ordered: family checks distinguish trajectory
    # direction even when two opposite directions have the same support.
    denominator = lcm(*(w.denominator for w in wt_lo + wt_hi))
    integer_lo = [w.numerator * (denominator // w.denominator) for w in wt_lo]
    integer_hi = [w.numerator * (denominator // w.denominator) for w in wt_hi]
    integer_endpoints = Counter()
    for vec, mult in type_hist:
        a_num = sum(c * w for c, w in zip(vec, integer_lo) if c)
        b_num = sum(c * w for c, w in zip(vec, integer_hi) if c)
        assert a_num != b_num, "every cycle needs a nonzero slope"
        integer_endpoints[a_num, b_num] += mult

    jumps = defaultdict(F)
    endpoint_hist = Counter()
    total_cycles = 0
    rational_endpoints = {}
    for (a_num, b_num), mult in integer_endpoints.items():
        if a_num not in rational_endpoints:
            rational_endpoints[a_num] = F(a_num, denominator)
        if b_num not in rational_endpoints:
            rational_endpoints[b_num] = F(b_num, denominator)
        a, b = rational_endpoints[a_num], rational_endpoints[b_num]
        # add_interval rounds a single-cycle density before multiplying by
        # mult. Equal-endpoint aggregation therefore also preserves ceilings.
        add_interval(jumps, min(a, b), max(a, b), mult / abs(b - a),
                     row.get("density_ceiling_denominator"), mult)
        endpoint_hist[a, b] += mult
        total_cycles += mult

    fam = row["family"]
    degree = Counter(x for p in pairs for x in p)
    if fam in ("bundle_chain", "parallel_bundle"):
        check_bundle(row, pairs, lo, hi, endpoint_hist)
    elif fam == "three_port_join":
        check_join(row, n, pairs)
    elif fam == "marked_ladder":
        k, twist = row["ladder"]["n"], row["ladder"]["twist"]
        assert n == 2 * k and set(degree.values()) == {3}
        assert total_cycles == 2 ** k + k * (k - 1) + twist
    elif fam in ("cubic_cover", "named_cubic", "wagner_affine"):
        assert set(degree.values()) == {3}
    if fam == "named_cubic":
        info, (_, p, q) = row["named"], row["source"]
        unit = [x * q / p for x in lo]
        assert all(x == y * p / (p + 1) for x, y in zip(lo, hi))
        if "catalogue_hist" in info:
            assert rank == info["catalogue_rank"] and sum(unit) == F(info["catalogue_total"])
            u_by_type = [x * q / p for x in wt_lo]
            hist = Counter()
            for vec, mult in type_hist:
                hist[sum(c * u for c, u in zip(vec, u_by_type) if c)] += mult
            assert hist == {F(k): v for k, v in info["catalogue_hist"].items()}
        name = info["name"]
        if name.startswith("GP("):
            std = generalized_petersen(*map(int, name[3:-1].split(",")))
        else:
            std = STANDARD_GRAPHS[name]
        assert std[0] == n and size_profile(*std) == size_profile(n, pairs)
    return rank, cost, jumps


def tetra_row(row):
    """K4 with prescribed triangle (T_i) and quadrilateral (Z) marginals."""
    T, Z, d = row["T"], row["Z"], row["den"]
    assert len(T) == 4 and len(Z) == 3 and d > 0 and sum(T) == sum(Z)
    k4 = tuple(combinations(range(4), 2))
    assert sorted(size_profile(4, k4).items()) == [(3, 4), (4, 3)]
    if row["kind"] == "tetra_polygon":
        bT, bZ = row["bT"], row["bZ"]
        widths = bT + bZ
        assert min(widths) > 0 and 2 * max(widths) <= sum(widths)
        if row.get("paired_positivity", False):
            # Z[i-1] corresponds to the partition (0,i) | its complement.
            # Its two associated physical edges only require these two
            # triangle-pair inequalities, not every Z against every pair.
            for i in (1, 2, 3):
                other = [j for j in range(4) if j not in (0, i)]
                limit = Z[i - 1] + bZ[i - 1]
                assert T[0] + T[i] - bT[0] - bT[i] > limit
                assert sum(T[j] - bT[j] for j in other) > limit
        else:
            low = min((T[a] - bT[a]) + (T[b] - bT[b]) for a, b in combinations(range(4), 2))
            assert low > max(z + c for z, c in zip(Z, bZ))
    elif row["kind"] == "tetra_anisotropic":
        b, bZ = row["b"], row["bZ"]
        bT = [b] * 4
        assert b > 0 and len(bZ) == 3 and min(bZ) > 0
        squares = [c * c for c in bZ]
        # Quadrilateral vectors (0,p,-q),(-r,0,q),(r,-p,0) exist.
        assert 2 * max(squares) <= sum(squares)
        capacities = []
        for i, c in zip((1, 2, 3), bZ):
            limit = min(T[0] + T[i], sum(T) - T[0] - T[i])
            margin = limit - Z[i - 1]
            assert margin > c
            capacities.append(margin * margin - c * c)
        # Choose triangle coordinate squares proportional to these capacities.
        # Then each of the six physical edge squared margins is strict.
        assert sum(capacities) > 4 * b * b
    else:
        assert row["kind"] == "tetra_tight"
        b, c = row["b"], row["c"]
        bT, bZ = [b] * 4, [c] * 3
        assert b > 0 and c > 0
        for i in (1, 2, 3):
            limit = min(T[0] + T[i], sum(T) - T[0] - T[i])
            margin = F(limit - Z[i - 1])
            assert margin > 0 and margin ** 2 > F(4 * b * b, 3) + c * c
    jumps = defaultdict(F)
    for x, h in zip(T + Z, bT + bZ):
        assert x - h > 0
        add_interval(jumps, F(x - h, d), F(x + h, d), F(d, 2 * h),
                     row.get("density_ceiling_denominator"))
    return 3, F(sum(T), 2 * d), jumps


def k3m_row(row):
    m, T, G, c, d = (row[k] for k in ("m", "T", "G", "c", "den"))
    assert m >= 3 and len(T) == 3 and sum(T) == 2 * G and d > 0
    if row["kind"] in ("k3m_polygon", "k3m_tight"):
        widths = row["bT"]
        assert len(widths) == 3 and min(widths) > 0 and c > 0
        if row["kind"] == "k3m_polygon":
            polygon = list(widths) + [2 * c]
            assert 2 * max(polygon) <= sum(polygon)
        else:
            # Perpendicular components have squared lengths a_i/9.
            # Heron's polynomial is nonnegative exactly when these three
            # lengths can close a (possibly degenerate) plane triangle.
            a = [9 * b * b - 4 * c * c for b in widths]
            assert min(a) >= 0
            assert 2 * sum(a[i] * a[j] for i, j in combinations(range(3), 2)) >= sum(x * x for x in a)
            for t, b in zip(T, widths):
                assert G > t and 3 * (G - t) ** 2 > 3 * b * b - c * c
    else:
        b = row["b"]
        assert b > 0 and c > 0 and 2 * c <= 3 * b
        widths = [b, b, b]
    assert min(t - b for t, b in zip(T, widths)) > 0
    if row["kind"] != "k3m_tight":
        assert max(t + b for t, b in zip(T, widths)) < G - c
    pairs = tuple((i, 3 + a) for i in range(3) for a in range(m))
    tids = tuple(i for i in range(3) for _ in range(m))
    type_hist = cycle_type_histogram(m + 3, pairs, tids, 3)
    omit = Counter()
    for vec, mult in type_hist:
        cyc_len = sum(vec)
        omitted = tuple(i for i in range(3) if vec[i] == 0)
        omit[cyc_len, omitted] += mult
    want = {(4, (i,)): comb(m, 2) for i in range(3)}
    want[6, ()] = 6 * comb(m, 3)
    assert omit == want
    lengths = [F(G - t, 2 * d) for t in T]
    assert sum(lengths) * m == F(m * G, 2 * d)
    jumps = defaultdict(F)
    for t, b in zip(T, widths):
        add_interval(jumps, F(t - b, d), F(t + b, d), F(comb(m, 2) * d, 2 * b),
                     row.get("density_ceiling_denominator"), comb(m, 2))
    add_interval(jumps, F(G - c, d), F(G + c, d), F(6 * comb(m, 3) * d, 2 * c),
                 row.get("density_ceiling_denominator"), 6 * comb(m, 3))
    return 2 * m - 2, F(m * G, 2 * d), jumps



def radius_bracket(square, denominator):
    """Return rational L <= sqrt(square) <= H, with exact integer checks."""
    assert square > 0 and isinstance(denominator, int) and denominator > 0
    a, b = square.numerator, square.denominator
    k = isqrt((a * denominator * denominator) // b)
    lo = F(k, denominator)
    exact = k * k * b == a * denominator * denominator
    hi = lo if exact else F(k + 1, denominator)
    assert 0 < lo and lo * lo <= square <= hi * hi
    return lo, hi


def sphere_edges_row(row):
    """Physical edges c_e + v_e . omega, omega uniform on the 2-sphere.

    A cycle has centre C and true uniform radius ||sum(v_e)||.  For exact
    rational L <= radius <= H, its density is bounded above by 1/(2L)
    on [C-H,C+H]. The total envelope need not have integral equal to the
    number of cycles; an overestimate is intentional and conservative.
    """
    n, edges = row["vertices"], row["edges"]
    assert isinstance(n, int) and 1 <= n < 64
    assert all(len(edge) == 6 for edge in edges)
    pairs = tuple(tuple(sorted((e[0], e[1]))) for e in edges)
    adj = adjacency(n, pairs)
    assert is_connected(n, adj)
    parameters = [tuple(F(v) for v in e[2:]) for e in edges]
    for c, vx, vy, vz in parameters:
        assert c > 0 and c * c > vx * vx + vy * vy + vz * vz
    denominator = row["envelope_den"]
    assert isinstance(denominator, int) and 1 <= denominator <= 10 ** 18
    unique, tids, groups = {}, [], []
    for par in parameters:
        if par not in unique:
            unique[par] = len(groups)
            groups.append(par)
        tids.append(unique[par])
    hist = cycle_type_histogram(n, pairs, tuple(tids), len(groups))
    jumps = defaultdict(F)
    for vector, multiplicity in hist:
        c, vx, vy, vz = (
            sum((count * par[k] for count, par in zip(vector, groups) if count), F(0))
            for k in range(4)
        )
        square = vx * vx + vy * vy + vz * vz
        lo, hi = radius_bracket(square, denominator)
        add_interval(jumps, c - hi, c + hi, F(multiplicity, 1) / (2 * lo),
                     row.get("density_ceiling_denominator"), multiplicity)
    return len(pairs) - n + 1, sum((par[0] for par in parameters), F(0)), jumps


def bundle_sphere_row(row):
    """A chain of equal-edge bundles closed by one return edge.

    A station has k_i edges with common centre T_i/2 and common vector
    v_i/2, where ||v_i||=b_i. The global cycle has centre G and vector
    v_G with ||v_G||=c. The closing vector is v_G-sum(v_i)/2.
    The smallest possible norm of this resultant is the excess of the
    largest vector length over all the others, or zero. Strictly exceeding
    this norm by the closing centre proves positive closing-edge lengths.
    """
    stations, T, widths = row["stations"], row["T"], row["b"]
    G, c, den = row["G"], row["c"], row["den"]
    J = len(stations)
    assert 1 <= J < 63 and len(T) == len(widths) == J
    assert all(isinstance(k, int) and k >= 2 for k in stations)
    assert den > 0 and c > 0 and min(widths) > 0
    assert all(t > b for t, b in zip(T, widths))
    doubled_lengths = [2 * c] + list(widths)
    doubled_delta = max(0, 2 * max(doubled_lengths) - sum(doubled_lengths))
    assert 2 * G - sum(T) > doubled_delta
    pairs, tids = [], []
    for i, k in enumerate(stations):
        pairs.extend([(i, i + 1)] * k)
        tids.extend([i] * k)
    pairs.append((0, J))
    tids.append(J)
    hist = dict(cycle_type_histogram(J + 1, tuple(pairs), tuple(tids), J + 1))
    expected = {}
    for i, k in enumerate(stations):
        vector = tuple(2 if j == i else 0 for j in range(J + 1))
        expected[vector] = comb(k, 2)
    expected[(1,) * (J + 1)] = prod(stations)
    assert hist == expected, "bundle sphere cycle multiplicities disagree"
    rank = 1 + sum(k - 1 for k in stations)
    assert rank == len(pairs) - (J + 1) + 1
    cost = (F(G) + sum(F((k - 1) * t, 2) for k, t in zip(stations, T))) / den
    jumps = defaultdict(F)
    for k, t, b in zip(stations, T, widths):
        add_interval(jumps, F(t - b, den), F(t + b, den), F(comb(k, 2) * den, 2 * b),
                     row.get("density_ceiling_denominator"), comb(k, 2))
    add_interval(jumps, F(G - c, den), F(G + c, den), F(prod(stations) * den, 2 * c),
                 row.get("density_ceiling_denominator"), prod(stations))
    return rank, cost, jumps

def row_column(row):
    if "density_ceiling_denominator" in row:
        denominator = row["density_ceiling_denominator"]
        assert type(denominator) is int and denominator > 0
    kind = row["kind"]
    if kind == "affine":
        result = affine_row(row)
    elif kind == "sphere_edges":
        result = sphere_edges_row(row)
    elif kind == "bundle_sphere":
        result = bundle_sphere_row(row)
    elif kind in ("simplex4_edges", "simplex5_edges"):
        assert row.get('simplex_majorant_degree', 0) == 0, 'quadratic simplex requires profile evaluation'
        result = simplex_nd_row(row)
    elif kind in ("tetra_polygon", "tetra_tight", "tetra_anisotropic"):
        result = tetra_row(row)
    else:
        assert kind in ("k3m", "k3m_polygon", "k3m_tight")
        result = k3m_row(row)
    assert result[0] == row["rank"] and result[1] == F(row["cost"])
    if 'step_envelope_knots' in row:
        result = (result[0], result[1],
                  coarsen_step_envelope(result[2], row['step_envelope_knots']))
    return result


def coarsen_step_envelope(jumps, declared_knots):
    """Rebuild a step majorant by exact maxima on declared rational cells.

    The source is already reconstructed from the physical metric law.
    Each supplied cell receives the maximum of every overlapping source
    slab, including any gaps of height zero. No proposed cell heights are
    read. This transformation leaves physical rank and expected cost intact.
    """
    assert jumps and isinstance(declared_knots, list) and len(declared_knots) >= 2
    assert all(isinstance(value, (str, int)) and not isinstance(value, bool)
               for value in declared_knots)
    knots = list(map(F, declared_knots))
    assert SUPPORT_LOW <= knots[0] <= min(jumps)
    assert max(jumps) <= knots[-1] <= SUPPORT_HIGH
    assert all(left < right for left, right in zip(knots, knots[1:]))
    points = sorted(set(jumps) | set(knots))
    heights = [F(0)]*(len(knots)-1)
    load = F(0)
    cell = 0
    for left, right in zip(points, points[1:]):
        load += jumps.get(left, F(0))
        assert load >= 0
        while knots[cell+1] <= left:
            cell += 1
        assert knots[cell] <= left < right <= knots[cell+1]
        heights[cell] = max(heights[cell], load)
    assert load+jumps.get(points[-1], F(0)) == 0
    result = defaultdict(F)
    for left, right, height in zip(knots, knots[1:], heights):
        if height:
            add_interval(result, left, right, height)
    assert result
    return result


def simplex_nd_cycle_segments(corners):
    """Exact cubic/quartic densities of uniform simplex projections.

    For d+1 corner lengths, the density is d times the confluent divided
    difference of (a-g)_+^(d-1), with nodes a equal to the corner lengths.
    A repeated-node entry of order r is the r-th derivative divided by r!.
    Coefficients are in ascending global powers of g. This construction
    is independent of the Cox--de Boor recursion used in discovery.
    """
    values = sorted(map(F, corners))
    dimension = len(values)-1
    assert dimension in (4, 5)
    assert 2 <= values[0] < values[-1] <= SUPPORT_HIGH
    degree = dimension-1
    points = sorted(set(values))
    pieces = []
    for left, right in zip(points, points[1:]):
        middle = (left+right)/2

        def confluent_entry(node, order):
            if node < middle or order > degree:
                return (F(0),)*dimension
            reduced_degree = degree-order
            return tuple(
                F(comb(degree, order)*comb(reduced_degree, k)*(-1)**k)
                *node**(reduced_degree-k) if k <= reduced_degree else F(0)
                for k in range(dimension))

        table = [confluent_entry(node, 0) for node in values]
        for order in range(1, dimension+1):
            table = [
                confluent_entry(values[i], order)
                if values[i] == values[i+order]
                else tuple((b-a)/(values[i+order]-values[i])
                           for a, b in zip(table[i], table[i+1]))
                for i in range(dimension+1-order)]
        pieces.append((left, right, tuple(dimension*x for x in table[0])))
    # Unit probability and the barycentric mean are checked independently
    # of the later Bernstein envelope or user-provided partition.
    area = moment = F(0)
    for left, right, coefficients in pieces:
        for k, coefficient in enumerate(coefficients):
            area += coefficient*(right**(k+1)-left**(k+1))/(k+1)
            moment += coefficient*(right**(k+2)-left**(k+2))/(k+2)
    assert area == 1 and moment == sum(values, F(0))/(dimension+1)
    return pieces


def polynomial_bernstein_coefficients(coefficients, left, right):
    """Exact Bernstein controls after g=left+(right-left)*t, 0<=t<=1."""
    assert left < right
    degree = len(coefficients)-1
    width = right-left
    local_power = [
        width**j*sum((coefficients[k]*comb(k, j)*left**(k-j)
                     for k in range(j, degree+1)), F(0))
        for j in range(degree+1)]
    return tuple(
        sum((local_power[j]*F(comb(i, j), comb(degree, j))
             for j in range(i+1)), F(0))
        for i in range(degree+1))


def simplex_nd_physical_pieces(row):
    """Rebuild every cubic/quartic simplex density from physical metrics."""
    assert row['kind'] in ('simplex4_edges', 'simplex5_edges')
    dimension = 4 if row['kind'] == 'simplex4_edges' else 5
    n, edges = row['vertices'], row['edges']
    assert type(n) is int and 1 <= n < 64
    assert isinstance(edges, list) and edges
    assert all(len(edge) == dimension+3 for edge in edges)
    pairs = tuple(tuple(sorted(edge[:2])) for edge in edges)
    assert is_connected(n, adjacency(n, pairs))
    parameters = [tuple(F(x) for x in edge[2:]) for edge in edges]
    assert all(min(values) >= 0 and max(values) > 0 for values in parameters)
    rank = len(pairs)-n+1
    cost = sum((sum(values, F(0)) for values in parameters), F(0))/(dimension+1)
    assert rank == row['rank'] and cost == F(row['cost'])
    groups, tids, indices = [], [], {}
    for values in parameters:
        if values not in indices:
            indices[values] = len(groups)
            groups.append(values)
        tids.append(indices[values])
    histogram = cycle_type_histogram(n, pairs, tuple(tids), len(groups))
    assert histogram
    events = defaultdict(lambda: [F(0)]*dimension)
    for counts, multiplicity in histogram:
        corners = [sum((count*values[k] for count, values in zip(counts, groups)
                        if count), F(0)) for k in range(dimension+1)]
        for left, right, coefficients in simplex_nd_cycle_segments(corners):
            for k, coefficient in enumerate(coefficients):
                events[left][k] += multiplicity*coefficient
                events[right][k] -= multiplicity*coefficient
    # Preserve zero aggregate jumps: every physical corner knot is part
    # of the canonical slab indexing used by bernstein_partition.
    points = sorted(events)
    current = [F(0)]*dimension
    pieces = []
    for left, right in zip(points, points[1:]):
        current = [value+delta for value, delta in zip(current, events[left])]
        if any(current):
            pieces.append((left, right, tuple(current)))
    assert not any(value+delta for value, delta in zip(current, events[points[-1]]))
    return rank, cost, pieces


def simplex_nd_partition_cells(row, pieces):
    """Validate complete ordered dyadic coverage without trusting heights."""
    partition = row['bernstein_partition']
    assert isinstance(partition, list) and partition
    cursor = 0
    for segment_index, (left, right, coefficients) in enumerate(pieces):
        next_left = left
        while next_left < right:
            assert cursor < len(partition), 'incomplete Bernstein cell coverage'
            cell = partition[cursor]
            assert isinstance(cell, list) and len(cell) == 3
            index, level, ordinal = cell
            assert all(type(value) is int for value in cell)
            assert index == segment_index and 0 <= level <= 64
            assert 0 <= ordinal < 2**level
            width = (right-left)/2**level
            cell_left = left+ordinal*width
            cell_right = cell_left+width
            assert cell_left == next_left and cell_left < cell_right <= right
            yield cell_left, cell_right, coefficients
            next_left = cell_right
            cursor += 1
        assert next_left == right
    assert cursor == len(partition), 'extra or overlapping Bernstein cells'


def simplex_nd_row(row):
    """Physical d=4/5 simplex metrics with a certified step majorant.

    The maximum exact Bernstein control bounds each polynomial on its
    cell. Optional density rounding is applied only after that maximum.
    No supplied polynomial, height or cycle cache is trusted.
    """
    degree = row.get('simplex_majorant_degree', 0)
    assert type(degree) is int and degree == 0
    assert 'coefficient_ceiling_denominator' not in row
    assert row['bernstein_height_rule'] == 'exact maximum of degree-(d-1) Bernstein coefficients'
    rank, cost, pieces = simplex_nd_physical_pieces(row)
    jumps = defaultdict(F)
    for cell_left, cell_right, coefficients in simplex_nd_partition_cells(row, pieces):
            controls = polynomial_bernstein_coefficients(coefficients, cell_left, cell_right)
            height = max(controls)
            assert height > 0
            add_interval(jumps, cell_left, cell_right, height,
                         row.get('density_ceiling_denominator'))
    return rank, cost, jumps


def simplex_nd_quadratic_row(row):
    """Exact quadratic upper envelopes of physical cubic/quartic densities.

    On a cell g=m+t, |t|<=h, write p(m+t)=sum b_k*t^k. Then
    Q=p_2+|b_3|*h^3+max(b_4,0)*h^4 dominates p pointwise, where
    p_2=b_0+b_1*t+b_2*t^2. The original density is nonnegative, so Q
    is nonnegative as well. The remainder proof uses only |t|<=h and
    t^4>=0. Optional upward rounding of global coefficients preserves
    domination on the nonnegative cycle-length support.
    """
    degree = row.get('simplex_majorant_degree')
    assert type(degree) is int and degree == 2
    assert row['simplex_quadratic_majorant_rule'] == 'centered_cubic_quartic_remainder_bound'
    assert 'density_ceiling_denominator' not in row
    assert 'step_envelope_knots' not in row
    ceiling = row.get('coefficient_ceiling_denominator')
    if ceiling is not None:
        assert type(ceiling) is int and ceiling > 0
    rank, cost, pieces = simplex_nd_physical_pieces(row)
    events = defaultdict(lambda: [F(0), F(0), F(0)])
    for left, right, coefficients in simplex_nd_partition_cells(row, pieces):
        middle, halfwidth = (left+right)/2, (right-left)/2
        local = [sum((coefficients[k]*comb(k,j)*middle**(k-j)
                      for k in range(j,len(coefficients))), F(0))
                 for j in range(5)]
        remainder = abs(local[3])*halfwidth**3+max(local[4], F(0))*halfwidth**4
        b0, b1, b2 = local[:3]
        quadratic = [b0+remainder-b1*middle+b2*middle*middle,
                     b1-2*b2*middle, b2]
        if ceiling is not None:
            rounded = []
            for coefficient in quadratic:
                scaled = coefficient*ceiling
                rounded.append(F(-((-scaled.numerator)//scaled.denominator), ceiling))
            assert all(F(0) <= after-before < F(1,ceiling)
                       for after,before in zip(rounded,quadratic))
            quadratic = rounded
        minimum, maximum = quadratic_extrema(quadratic, left, right)
        assert minimum >= 0 and maximum > 0
        for k, coefficient in enumerate(quadratic):
            events[left][k] += coefficient
            events[right][k] -= coefficient
    return rank, cost, {point:tuple(delta) for point,delta in events.items() if any(delta)}


def add_profile_interval(events, left, right, height_left, height_right,
                         coefficient_denominator=None, multiplicity=1):
    """Add one linear cycle density, with an optional rational majorant.

    Global intercept and slope are rounded upwards before multiplicity.
    The added polynomial is nonnegative on g>=0, so it remains an upper
    envelope even when the original slope or intercept is negative.
    """
    assert SUPPORT_LOW <= left < right <= SUPPORT_HIGH
    assert height_left >= 0 and height_right >= 0
    assert height_left+height_right > 0
    assert type(multiplicity) is int and multiplicity > 0
    slope = (height_right-height_left)/(right-left)
    intercept = height_left-slope*left
    if coefficient_denominator is not None:
        assert type(coefficient_denominator) is int and coefficient_denominator > 0
        def ceiling(value):
            d = coefficient_denominator
            return F(-((-value.numerator*d)//value.denominator), d)
        rounded_intercept, rounded_slope = ceiling(intercept), ceiling(slope)
        assert 0 <= rounded_intercept-intercept < F(1,coefficient_denominator)
        assert 0 <= rounded_slope-slope < F(1,coefficient_denominator)
        intercept, slope = rounded_intercept, rounded_slope
    intercept *= multiplicity
    slope *= multiplicity
    events[left][0] += intercept
    events[left][1] += slope
    events[right][0] -= intercept
    events[right][1] -= slope


def simplex_row(row):
    """Uniform probability on a rational triangle of physical edge metrics.

    Edges store [u,v,x0,x1,x2]. The shared barycentric parameter has law
    Dirichlet(1,1,1). Each nonconstant cycle marginal is a triangular,
    piecewise-linear density, including the repeated-corner limits. Optional
    upward coefficient rounding is an envelope, not a new probability law.
    """
    assert 'density_ceiling_denominator' not in row
    coefficient_denominator = row.get('coefficient_ceiling_denominator')
    if coefficient_denominator is not None:
        assert type(coefficient_denominator) is int and coefficient_denominator > 0
    n = row['vertices']
    pairs = tuple(tuple(sorted(edge[:2])) for edge in row['edges'])
    corners = [tuple(F(x) for x in edge[2:]) for edge in row['edges']]
    assert all(len(values) == 3 and min(values) >= 0 and max(values) > 0
               for values in corners)
    assert is_connected(n, adjacency(n, pairs))
    rank = len(pairs)-n+1
    cost = sum((sum(values, F(0)) for values in corners), F(0))/3
    types = {}
    tids = []
    values = []
    for triple in corners:
        if triple not in types:
            types[triple] = len(values)
            values.append(triple)
        tids.append(types[triple])
    histogram = cycle_type_histogram(n, pairs, tuple(tids), len(values))
    events = defaultdict(lambda: [F(0), F(0)])
    for counts, multiplicity in histogram:
        cycle = [sum((count*triple[k] for count, triple in zip(counts, values)), F(0))
                 for k in range(3)]
        a, b, c = sorted(cycle)
        # New simplex columns are deliberately head-free. This keeps every
        # residual-head quantile rational even when general_head is enabled.
        assert 2 <= a < c <= SUPPORT_HIGH, 'constant or short simplex cycle'
        if a == b:
            add_profile_interval(events, a, c, F(2, 1)/(c-a), F(0),
                                 coefficient_denominator, multiplicity)
        elif b == c:
            add_profile_interval(events, a, c, F(0), F(2, 1)/(c-a),
                                 coefficient_denominator, multiplicity)
        else:
            height = F(2, 1)/(c-a)
            add_profile_interval(events, a, b, F(0), height,
                                 coefficient_denominator, multiplicity)
            add_profile_interval(events, b, c, height, F(0),
                                 coefficient_denominator, multiplicity)
    assert rank == row['rank'] and cost == F(row['cost'])
    return rank, cost, {point: tuple(delta) for point, delta in events.items() if any(delta)}


def row_profile(row):
    """Return rank, cost, and global intercept/slope jump events."""
    if row['kind'] == 'simplex_edges':
        assert 'step_envelope_knots' not in row
        return simplex_row(row)
    rank, cost, jumps = row_column(row)
    return rank, cost, {point: (jump, F(0)) for point, jump in jumps.items()}


def profile_segments(events):
    """Canonical [left,right,height_left,height_right] rational segments."""
    points = sorted(events)
    intercept = slope = F(0)
    segments = []
    for left, right in zip(points, points[1:]):
        da, db = events[left]
        intercept += da
        slope += db
        hleft, hright = intercept+slope*left, intercept+slope*right
        assert hleft >= 0 and hright >= 0
        if hleft or hright:
            segments.append([fs(left), fs(right), fs(hleft), fs(hright)])
    if points:
        da, db = events[points[-1]]
        assert intercept+da == 0 and slope+db == 0
    return segments


def quadratic_value(coefficients, point):
    """Evaluate ascending global coefficients c0+c1*g+c2*g^2."""
    c0, c1, c2 = coefficients
    return c0+point*(c1+point*c2)


def quadratic_extrema(coefficients, left, right):
    """Exact endpoint and interior stationary values on one closed slab."""
    assert left < right
    values = [quadratic_value(coefficients, left),
              quadratic_value(coefficients, right)]
    c0, c1, c2 = coefficients
    if c2:
        stationary = -c1/(2*c2)
        if left < stationary < right:
            values.append(quadratic_value(coefficients, stationary))
    return min(values), max(values)


def sphere5_edges_row(row):
    """Physical edges c_e+v_e.U with U uniform on S^4 in R^5.

    The true cycle density is 3/(4*rho)*(1-((g-C)/rho)^2) on
    [C-rho,C+rho]. For rational 0<L<=rho<=H its pointwise upper
    envelope is 3/(4*L)*(1-((g-C)/H)^2) on [C-H,C+H].
    Optional upward rounding of each global polynomial coefficient
    also preserves pointwise domination, since all support points
    are nonnegative. Multiplicity is applied after coefficient rounding.
    """
    assert 'density_ceiling_denominator' not in row
    n, edges = row['vertices'], row['edges']
    assert type(n) is int and 1 <= n < 64
    assert all(len(edge) == 8 for edge in edges)
    pairs = tuple(tuple(sorted(edge[:2])) for edge in edges)
    assert is_connected(n, adjacency(n, pairs))
    parameters = [tuple(F(value) for value in edge[2:]) for edge in edges]
    for values in parameters:
        center, vector = values[0], values[1:]
        assert center > 0 and center*center > sum((z*z for z in vector), F(0))
    denominator = row['envelope_den']
    assert type(denominator) is int and 1 <= denominator <= 10**18
    ceiling = row.get('coefficient_ceiling_denominator')
    if ceiling is not None:
        assert type(ceiling) is int and ceiling > 0
    types, tids, groups = {}, [], []
    for values in parameters:
        if values not in types:
            types[values] = len(groups)
            groups.append(values)
        tids.append(types[values])
    histogram = cycle_type_histogram(n, pairs, tuple(tids), len(groups))
    events = defaultdict(lambda: [F(0), F(0), F(0)])
    for counts, multiplicity in histogram:
        values = [sum((count*group[k] for count, group in zip(counts, groups)
                       if count), F(0)) for k in range(6)]
        center, vector = values[0], values[1:]
        square = sum((z*z for z in vector), F(0))
        low, high = radius_bracket(square, denominator)
        left, right = center-high, center+high
        # A quadratic occupied short head would generally require an
        # algebraic quantile. This construction deliberately stays head-free.
        assert 2 <= left < right <= SUPPORT_HIGH
        scale = F(3)/(4*low)
        coefficients = [scale*(1-center*center/(high*high)),
                        2*scale*center/(high*high), -scale/(high*high)]
        if ceiling is not None:
            rounded = []
            for coefficient in coefficients:
                value = coefficient*ceiling
                numerator = -((-value.numerator)//value.denominator)
                rounded.append(F(numerator, ceiling))
            assert all(after >= before for after, before in zip(rounded, coefficients))
            coefficients = rounded
        minimum, maximum = quadratic_extrema(coefficients, left, right)
        assert minimum >= 0 and maximum > 0
        assert coefficients[2] <= 0
        for k, coefficient in enumerate(coefficients):
            events[left][k] += multiplicity*coefficient
            events[right][k] -= multiplicity*coefficient
    rank = len(pairs)-n+1
    cost = sum((values[0] for values in parameters), F(0))
    assert rank == row['rank'] and cost == F(row['cost'])
    return rank, cost, {point: tuple(delta) for point, delta in events.items() if any(delta)}


def simplex3_cycle_segments(corners):
    """Quadratic density of four uniform barycentric corner lengths.

    The density is three times the confluent divided difference of
    (a-g)_+^2 at the four sorted corner values a. Repeated values use
    derivatives divided by factorials. All polynomial coefficients below
    are global, in ascending powers of g.
    """
    values = sorted(map(F, corners))
    assert len(values) == 4 and 2 <= values[0] < values[-1] <= SUPPORT_HIGH
    knots = sorted(set(values))
    segments = []
    for left, right in zip(knots, knots[1:]):
        middle = (left+right)/2
        table = [(a*a, -2*a, F(1)) if a > middle else (F(0),)*3 for a in values]
        for order in range(1, 4):
            next_table = []
            for i in range(4-order):
                if values[i] == values[i+order]:
                    a = values[i]
                    if a <= middle or order == 3:
                        entry = (F(0),)*3
                    elif order == 1:
                        entry = (2*a, F(-2), F(0))
                    else:
                        entry = (F(1), F(0), F(0))
                else:
                    gap = values[i+order]-values[i]
                    entry = tuple((b-a)/gap for a,b in zip(table[i],table[i+1]))
                next_table.append(entry)
            table = next_table
        coefficients = tuple(3*x for x in table[0])
        minimum, maximum = quadratic_extrema(coefficients, left, right)
        assert minimum >= 0 and maximum > 0
        segments.append((left, right, coefficients))
    return segments


def simplex3_row(row):
    """Uniform probability on a rational 3-simplex of physical metrics.

    Edges store [u,v,x0,x1,x2,x3]. Each coordinate is nonnegative and at
    least one is positive, giving strictly positive lengths at every
    interior barycentric point. Boundary faces have measure zero.
    """
    assert 'density_ceiling_denominator' not in row
    n, edges = row['vertices'], row['edges']
    assert type(n) is int and 1 <= n < 64
    assert all(len(edge) == 6 for edge in edges)
    pairs = tuple(tuple(sorted(edge[:2])) for edge in edges)
    assert is_connected(n, adjacency(n, pairs))
    parameters = [tuple(F(x) for x in edge[2:]) for edge in edges]
    assert all(min(values) >= 0 and max(values) > 0 for values in parameters)
    ceiling = row.get('coefficient_ceiling_denominator')
    if ceiling is not None:
        assert type(ceiling) is int and ceiling > 0
    types, tids, groups = {}, [], []
    for values in parameters:
        if values not in types:
            types[values] = len(groups)
            groups.append(values)
        tids.append(types[values])
    histogram = cycle_type_histogram(n, pairs, tuple(tids), len(groups))
    events = defaultdict(lambda: [F(0), F(0), F(0)])
    for counts, multiplicity in histogram:
        corners = [sum((count*values[k] for count,values in zip(counts,groups)
                        if count), F(0)) for k in range(4)]
        for left, right, coefficients in simplex3_cycle_segments(corners):
            if ceiling is not None:
                rounded = []
                for coefficient in coefficients:
                    value = coefficient*ceiling
                    numerator = -((-value.numerator)//value.denominator)
                    rounded.append(F(numerator, ceiling))
                assert all(a >= b for a,b in zip(rounded,coefficients))
                coefficients = rounded
            minimum, maximum = quadratic_extrema(coefficients, left, right)
            assert minimum >= 0 and maximum > 0
            for k, coefficient in enumerate(coefficients):
                events[left][k] += multiplicity*coefficient
                events[right][k] -= multiplicity*coefficient
    rank = len(pairs)-n+1
    cost = sum((sum(values,F(0)) for values in parameters),F(0))/4
    assert rank == row['rank'] and cost == F(row['cost'])
    return rank, cost, {point: tuple(delta) for point,delta in events.items() if any(delta)}


def box3_cycle_segments(center, vector):
    """Convolve one to three centered uniform laws, exactly.

    This implementation uses repeated CDF differences, independently of
    the truncated-power inclusion-exclusion formula used in discovery.
    Each convolution by Uniform[-a,a] sends f to
    (F(g+a)-F(g-a))/(2a).  The resulting density has degree at most two.
    Zero coordinates are removed; an entirely constant cycle is rejected.
    """
    center = F(center)
    amplitudes = [abs(F(x)) for x in vector if F(x)]
    assert len(vector) == 3 and amplitudes
    radius = sum(amplitudes, F(0))
    assert 2 <= center-radius < center+radius <= SUPPORT_HIGH

    def trim(values):
        values = list(values)
        while len(values) > 1 and not values[-1]:
            values.pop()
        return tuple(values)

    def shifted(coefficients, shift):
        result = [F(0)]*len(coefficients)
        for k, value in enumerate(coefficients):
            for j in range(k+1):
                result[j] += value*comb(k,j)*shift**(k-j)
        return trim(result)

    first = amplitudes[0]
    segments = [(-first, first, (1/(2*first),))]
    for amplitude in amplitudes[1:]:
        cdf, total = [], F(0)
        for left, right, coefficients in segments:
            primitive = [F(0)]+[value/(k+1) for k,value in enumerate(coefficients)]
            primitive[0] = total-sum((value*left**k for k,value in enumerate(primitive)),F(0))
            total = sum((value*right**k for k,value in enumerate(primitive)),F(0))
            cdf.append((left,right,trim(primitive)))
        assert total == 1

        def cdf_at(point):
            if point < segments[0][0]:
                return (F(0),)
            if point > segments[-1][1]:
                return (F(1),)
            for left,right,coefficients in cdf:
                if left < point < right:
                    return coefficients
            raise AssertionError('CDF evaluation must avoid its knots')

        old_knots = {t for left,right,_ in segments for t in (left,right)}
        knots = sorted({t+offset for t in old_knots for offset in (-amplitude,amplitude)})
        following = []
        for left,right in zip(knots,knots[1:]):
            middle = (left+right)/2
            plus = shifted(cdf_at(middle+amplitude),amplitude)
            minus = shifted(cdf_at(middle-amplitude),-amplitude)
            size = max(len(plus),len(minus))
            coefficients = trim([((plus[k] if k<len(plus) else 0)
                                  -(minus[k] if k<len(minus) else 0))/(2*amplitude)
                                 for k in range(size)])
            assert len(coefficients) <= 3
            following.append((left,right,coefficients))
        segments = following
    answer = []
    area = F(0)
    for left,right,coefficients in segments:
        coefficients = shifted(coefficients,-center)
        coefficients += (F(0),)*(3-len(coefficients))
        left,right = left+center,right+center
        minimum,maximum = quadratic_extrema(coefficients,left,right)
        assert minimum >= 0 and maximum > 0
        area += sum((value*(right**(k+1)-left**(k+1))/(k+1)
                     for k,value in enumerate(coefficients)),F(0))
        answer.append((left,right,coefficients))
    assert area == 1
    return answer


def box3_edges_row(row):
    """Physical edges c+v.U for three independent Uniform[-1,1] coordinates."""
    assert 'density_ceiling_denominator' not in row
    n,edges = row['vertices'],row['edges']
    assert type(n) is int and 1 <= n < 64
    assert all(len(edge)==6 for edge in edges)
    pairs = tuple(tuple(sorted(edge[:2])) for edge in edges)
    assert is_connected(n,adjacency(n,pairs))
    parameters = [tuple(F(x) for x in edge[2:]) for edge in edges]
    assert all(values[0] > sum((abs(x) for x in values[1:]),F(0))
               for values in parameters)
    ceiling = row.get('coefficient_ceiling_denominator')
    if ceiling is not None:
        assert type(ceiling) is int and ceiling > 0
    types,tids,groups = {},[],[]
    for values in parameters:
        if values not in types:
            types[values]=len(groups)
            groups.append(values)
        tids.append(types[values])
    histogram=cycle_type_histogram(n,pairs,tuple(tids),len(groups))
    events=defaultdict(lambda:[F(0),F(0),F(0)])
    for counts,multiplicity in histogram:
        values=[sum((count*group[k] for count,group in zip(counts,groups)
                     if count),F(0)) for k in range(4)]
        for left,right,coefficients in box3_cycle_segments(values[0],values[1:]):
            if ceiling is not None:
                rounded=[]
                for coefficient in coefficients:
                    value=coefficient*ceiling
                    numerator=-((-value.numerator)//value.denominator)
                    rounded.append(F(numerator,ceiling))
                assert all(a>=b for a,b in zip(rounded,coefficients))
                coefficients=rounded
            minimum,maximum=quadratic_extrema(coefficients,left,right)
            assert minimum>=0 and maximum>0
            for k,coefficient in enumerate(coefficients):
                events[left][k]+=multiplicity*coefficient
                events[right][k]-=multiplicity*coefficient
    rank=len(pairs)-n+1
    cost=sum((values[0] for values in parameters),F(0))
    assert rank==row['rank'] and cost==F(row['cost'])
    return rank,cost,{point:tuple(delta) for point,delta in events.items() if any(delta)}


def product_sphere2_radius_bounds(square, denominator):
    """Tightened rational brackets, including an exactly zero factor."""
    assert square >= 0 and type(denominator) is int and denominator > 0
    if not square:
        return F(0), F(0)
    k = isqrt((square.numerator*denominator*denominator)//square.denominator)
    floor = F(k, denominator)
    high = floor if floor*floor == square else F(k+1, denominator)
    low = max(floor, square/high)
    assert 0 < low and low*low <= square <= high*high
    return low, high


def product_sphere2_cycle_segments(center, squares, denominator):
    """Convolve two upper uniform intervals by their overlap length.

    A true S2 projection of radius rho is bounded by 1/(2L) on
    [-H,H], for 0<L<=rho<=H. Convolution of nonnegative measures
    preserves this order. A zero radius is an exact Dirac factor.
    This overlap-length construction is independent of the truncated-
    power convolution used to generate the exploratory columns.
    """
    assert len(squares) == 2 and any(squares)
    bounds = [product_sphere2_radius_bounds(z, denominator) for z in squares if z]
    total_radius = sum((high for low, high in bounds), F(0))
    assert 2 <= center-total_radius < center+total_radius <= SUPPORT_HIGH
    if len(bounds) == 1:
        low, high = bounds[0]
        return [(center-high, center+high, (1/(2*low), F(0), F(0)))], high/low
    (l1, h1), (l2, h2) = bounds
    large, small = max(h1, h2), min(h1, h2)
    left, left_middle = center-large-small, center-large+small
    right_middle, right = center+large-small, center+large+small
    slope = 1/(4*l1*l2)
    pieces = [(left, left_middle, (-slope*left, slope, F(0)))]
    if left_middle < right_middle:
        pieces.append((left_middle, right_middle, (2*small*slope, F(0), F(0))))
    pieces.append((right_middle, right, (slope*right, -slope, F(0))))
    area = sum((sum((co*(b**(k+1)-a**(k+1))/(k+1)
                     for k, co in enumerate(coefficients)), F(0))
                for a, b, coefficients in pieces), F(0))
    assert area == h1*h2/(l1*l2) >= 1
    return pieces, area


def product_sphere2_edges_row(row):
    """Edges c+v.Omega+w.Psi for two independent uniform S2 factors."""
    assert 'density_ceiling_denominator' not in row
    assert 'step_envelope_knots' not in row
    n, edges = row['vertices'], row['edges']
    assert type(n) is int and 1 <= n < 64
    assert all(len(edge) == 9 for edge in edges)
    pairs = tuple(tuple(sorted(edge[:2])) for edge in edges)
    assert is_connected(n, adjacency(n, pairs))
    parameters = [tuple(F(x) for x in edge[2:]) for edge in edges]
    for values in parameters:
        center = values[0]
        z1 = sum((x*x for x in values[1:4]), F(0))
        z2 = sum((x*x for x in values[4:7]), F(0))
        difference = center*center-z1-z2
        # These two strict square inequalities are equivalent to
        # center > sqrt(z1)+sqrt(z2), without algebraic arithmetic.
        assert center > 0 and difference > 0 and difference*difference > 4*z1*z2
    denominator = row['envelope_den']
    assert type(denominator) is int and 1 <= denominator <= 10**18
    ceiling = row.get('coefficient_ceiling_denominator')
    if ceiling is not None:
        assert type(ceiling) is int and ceiling > 0
    types, tids, groups = {}, [], []
    for values in parameters:
        if values not in types:
            types[values] = len(groups)
            groups.append(values)
        tids.append(types[values])
    histogram = cycle_type_histogram(n, pairs, tuple(tids), len(groups))
    events = defaultdict(lambda: [F(0), F(0), F(0)])
    for counts, multiplicity in histogram:
        values = [sum((count*group[k] for count, group in zip(counts, groups)
                       if count), F(0)) for k in range(7)]
        squares = [sum((x*x for x in values[start:start+3]), F(0))
                   for start in (1,4)]
        pieces, original_area = product_sphere2_cycle_segments(values[0], squares, denominator)
        rounded_area = F(0)
        for left, right, coefficients in pieces:
            if ceiling is not None:
                rounded = []
                for coefficient in coefficients:
                    value = coefficient*ceiling
                    numerator = -((-value.numerator)//value.denominator)
                    rounded.append(F(numerator, ceiling))
                assert all(after >= before for after, before in zip(rounded, coefficients))
                coefficients = rounded
            minimum, maximum = quadratic_extrema(coefficients, left, right)
            assert minimum >= 0 and maximum > 0 and coefficients[2] == 0
            rounded_area += sum((co*(right**(k+1)-left**(k+1))/(k+1)
                                 for k, co in enumerate(coefficients)), F(0))
            for k, coefficient in enumerate(coefficients):
                events[left][k] += multiplicity*coefficient
                events[right][k] -= multiplicity*coefficient
        assert rounded_area >= original_area >= 1
    rank, cost = len(pairs)-n+1, sum((values[0] for values in parameters), F(0))
    assert rank > 0 and rank == row['rank'] and cost == F(row['cost'])
    return rank, cost, {point: tuple(delta) for point, delta in events.items() if any(delta)}


def spherical_weight_parameters(row):
    """Normalize a nonnegative linear or squared-linear S2 weight."""
    if row['kind'] == 'tilted_sphere2_edges':
        vector = tuple(map(F, row['tilt']))
        assert len(vector) == 3 and sum((x*x for x in vector), F(0)) <= 1
        return 'linear', F(1), vector, F(1)
    assert row['kind'] == 'quadratic_tilt_sphere2_edges'
    weight = tuple(map(F, row['weight_linear']))
    assert len(weight) == 4
    a, vector = weight[0], weight[1:]
    normalization = a*a+sum((x*x for x in vector), F(0))/3
    assert normalization > 0
    return 'square', a, vector, normalization


def tilted_sphere2_cycle_segments(center, vector, parameters, denominator):
    """Conditional-circle calculation for a weighted spherical projection.

    Given Y=V.Omega, E[b.Omega|Y]=d*Y/z and its conditional
    variance is (1-Y^2/z)*(|b|^2-d^2/z)/2. This reconstructs
    the squared weight without assuming any stored cycle density.
    A rational outer radius and lower normalization radius then give
    a nonnegative quadratic upper density on a rational interval.
    """
    mode, a, weight, normalization = parameters
    square = sum((x*x for x in vector), F(0))
    assert square > 0, 'constant tilted spherical cycle'
    low, high = product_sphere2_radius_bounds(square, denominator)
    assert 2 <= center-high < center+high <= SUPPORT_HIGH
    d = sum((x*y for x,y in zip(weight,vector)), F(0))
    if mode == 'linear':
        local = [F(1), d/square, F(0)]
    else:
        perpendicular_square = sum((x*x for x in weight), F(0))-d*d/square
        assert perpendicular_square >= 0
        local = [a*a+perpendicular_square/2, 2*a*d/square,
                 d*d/(square*square)-perpendicular_square/(2*square)]
    # Exact uniform projection moments verify the probability normalization.
    assert local[0]+local[2]*square/3 == normalization
    left, right = -high, high
    if mode == 'linear':
        if local[1] > 0:
            left = max(left, -local[0]/local[1])
        elif local[1] < 0:
            right = min(right, -local[0]/local[1])
        assert left < right
    else:
        minimum, maximum = quadratic_extrema(local, left, right)
        local[0] += max(F(0), -minimum)
    b0, b1, b2 = local
    factor = 1/(2*low*normalization)
    coefficients = (factor*(b0-center*b1+center*center*b2),
                    factor*(b1-2*center*b2), factor*b2)
    left, right = center+left, center+right
    minimum, maximum = quadratic_extrema(coefficients, left, right)
    assert minimum >= 0 and maximum > 0
    area = sum((co*(right**(k+1)-left**(k+1))/(k+1)
                for k,co in enumerate(coefficients)), F(0))
    assert area >= 1
    return left, right, coefficients


def tilted_sphere2_edges_row(row):
    """Positive edges c+v.Omega under a nonuniform spherical probability."""
    assert 'density_ceiling_denominator' not in row
    assert 'step_envelope_knots' not in row
    weight = spherical_weight_parameters(row)
    mode, a, weight_vector, normalization = weight
    n, edges = row['vertices'], row['edges']
    assert type(n) is int and 1 <= n < 64
    assert all(len(edge) == 6 for edge in edges)
    pairs = tuple(tuple(sorted(edge[:2])) for edge in edges)
    assert is_connected(n, adjacency(n, pairs))
    parameters = [tuple(F(x) for x in edge[2:]) for edge in edges]
    for values in parameters:
        assert values[0] > 0 and values[0]*values[0] > sum((x*x for x in values[1:]), F(0))
    denominator = row['envelope_den']
    assert type(denominator) is int and 1 <= denominator <= 10**18
    ceiling = row.get('coefficient_ceiling_denominator')
    if ceiling is not None:
        assert type(ceiling) is int and ceiling > 0
    types, tids, groups = {}, [], []
    for values in parameters:
        if values not in types:
            types[values] = len(groups)
            groups.append(values)
        tids.append(types[values])
    histogram = cycle_type_histogram(n, pairs, tuple(tids), len(groups))
    events = defaultdict(lambda: [F(0), F(0), F(0)])
    for counts, multiplicity in histogram:
        values = [sum((count*group[k] for count,group in zip(counts,groups)
                       if count), F(0)) for k in range(4)]
        left, right, coefficients = tilted_sphere2_cycle_segments(
            values[0], values[1:], weight, denominator)
        if ceiling is not None:
            rounded = []
            for coefficient in coefficients:
                value = coefficient*ceiling
                rounded.append(F(-((-value.numerator)//value.denominator), ceiling))
            assert all(F(0) <= after-before < F(1,ceiling)
                       for after,before in zip(rounded,coefficients))
            coefficients = rounded
        minimum, maximum = quadratic_extrema(coefficients, left, right)
        assert minimum >= 0 and maximum > 0
        for k, coefficient in enumerate(coefficients):
            events[left][k] += multiplicity*coefficient
            events[right][k] -= multiplicity*coefficient
    center_cost = sum((values[0] for values in parameters), F(0))
    dot_sum = sum((sum((x*y for x,y in zip(values[1:],weight_vector)), F(0))
                   for values in parameters), F(0))
    mean_shift = dot_sum/3 if mode == 'linear' else 2*a*dot_sum/(3*normalization)
    rank, cost = len(pairs)-n+1, center_cost+mean_shift
    assert rank > 0 and cost > 0 and rank == row['rank'] and cost == F(row['cost'])
    return rank, cost, {point: tuple(delta) for point,delta in events.items() if any(delta)}


def dirichlet_cycle_polynomial(m, length, base, total):
    """A full-edge Dirichlet cycle density, by confluent differences.

    The m corner cycle lengths are length*base, repeated m-length times,
    and length*base+total, repeated length times. Their uniform simplex
    projection is the scaled Beta(length,m-length) law. This routine uses
    the repeated-node divided-difference definition, independently of the
    product expansion used to generate candidate columns.
    """
    assert type(m) is int and type(length) is int and 1 <= length < m
    assert base > 0 and total > 0
    left, right = length*base, length*base+total
    assert 2 <= left < right <= SUPPORT_HIGH
    nodes = [left]*(m-length)+[right]*length
    degree = m-2
    middle = (left+right)/2

    def derivative(node, order):
        if node < middle or order > degree:
            return (F(0),)*(degree+1)
        remaining = degree-order
        return tuple(F(comb(degree,order)*comb(remaining,k)*(-1)**k)
                     *node**(remaining-k) if k <= remaining else F(0)
                     for k in range(degree+1))

    table = [derivative(node,0) for node in nodes]
    for order in range(1,m):
        table = [derivative(nodes[i],order) if nodes[i] == nodes[i+order]
                 else tuple((b-a)/(nodes[i+order]-nodes[i])
                            for a,b in zip(table[i],table[i+1]))
                 for i in range(m-order)]
    coefficients = tuple((m-1)*value for value in table[0])
    moments = [sum((co*(right**(k+p+1)-left**(k+p+1))/(k+p+1)
                    for k,co in enumerate(coefficients)),F(0)) for p in range(3)]
    mean = left+total*F(length,m)
    variance = total*total*F(length*(m-length),m*m*(m+1))
    assert moments == [F(1),mean,mean*mean+variance]
    return left,right,coefficients


def dirichlet_uniform_row(row):
    """Physical x_e=a+L*Y_e, with Y uniform on the full edge simplex.

    The total edge cost is the constant m*a+L. Every simple cycle is
    independently enumerated. Its nonconstant marginal is rebuilt from
    repeated simplex knots, then majorized by a rational quadratic on
    each complete dyadic cell. Odd omitted Taylor terms are bounded by
    abs(b_k)*h^k; even omitted terms by max(b_k,0)*h^k.
    """
    assert row['kind'] == 'dirichlet_uniform_edges'
    assert 'density_ceiling_denominator' not in row
    assert 'step_envelope_knots' not in row
    n, edges = row['vertices'], row['edges']
    assert type(n) is int and 1 <= n < 64
    assert isinstance(edges,list) and edges and all(len(e)==2 for e in edges)
    pairs = tuple(tuple(sorted(e)) for e in edges)
    assert is_connected(n,adjacency(n,pairs))
    m = len(pairs)
    base, total = F(row['base_length']), F(row['simplex_total'])
    assert m >= 2 and base > 0 and total > 0
    rank, cost = m-n+1, m*base+total
    assert rank > 0 and rank == row['rank'] and cost == F(row['cost'])
    histogram = dict(size_profile(n,pairs))
    assert histogram and max(histogram) < m, 'constant Dirichlet cycle'
    assert row['beta_quadratic_majorant_rule'] == 'centered_all_orders_remainder_bound'
    partition = row['beta_quadratic_partition']
    assert isinstance(partition,list) and partition
    ceiling = row.get('coefficient_ceiling_denominator')
    if ceiling is not None:
        assert type(ceiling) is int and ceiling > 0
    events = defaultdict(lambda: [F(0),F(0),F(0)])
    cursor = 0
    for length,multiplicity in sorted(histogram.items()):
        left,right,coefficients = dirichlet_cycle_polynomial(m,length,base,total)
        coefficients = tuple(multiplicity*co for co in coefficients)
        covered = left
        while covered < right:
            assert cursor < len(partition), 'incomplete Dirichlet cell coverage'
            cell = partition[cursor]
            assert isinstance(cell,list) and len(cell)==3
            size,level,ordinal = cell
            assert all(type(value) is int for value in cell)
            assert size == length and 0 <= level <= 64 and 0 <= ordinal < 2**level
            width = total/2**level
            a,b = left+ordinal*width,left+(ordinal+1)*width
            assert a == covered and a < b <= right
            middle, halfwidth = (a+b)/2,(b-a)/2
            local = [sum((coefficients[k]*comb(k,j)*middle**(k-j)
                          for k in range(j,len(coefficients))),F(0))
                     for j in range(max(3,len(coefficients)))]
            remainder = sum(((abs(co) if j%2 else max(co,F(0)))*halfwidth**j
                             for j,co in enumerate(local) if j>=3),F(0))
            b0,b1,b2 = local[:3]
            quadratic = [b0+remainder-b1*middle+b2*middle*middle,
                         b1-2*b2*middle,b2]
            if ceiling is not None:
                rounded = []
                for co in quadratic:
                    scaled = co*ceiling
                    rounded.append(F(-((-scaled.numerator)//scaled.denominator),ceiling))
                assert all(F(0) <= after-before < F(1,ceiling)
                           for after,before in zip(rounded,quadratic))
                quadratic = rounded
            minimum,maximum = quadratic_extrema(quadratic,a,b)
            assert minimum >= 0 and maximum > 0
            for k,co in enumerate(quadratic):
                events[a][k] += co
                events[b][k] -= co
            covered=b
            cursor+=1
        assert covered==right
    assert cursor==len(partition), 'extra Dirichlet cells'
    return rank,cost,{point:tuple(delta) for point,delta in events.items() if any(delta)}


def is_quadratic_row(row):
    return (row['kind'] in ('sphere5_edges', 'simplex3_edges', 'box3_edges', 'dirichlet_uniform_edges', 'product_sphere2_edges',
                            'tilted_sphere2_edges', 'quadratic_tilt_sphere2_edges')
            or (row['kind'] in ('simplex4_edges', 'simplex5_edges')
                and row.get('simplex_majorant_degree', 0) == 2))


def row_quadratic_profile(row):
    """Return rank, cost, and ascending global polynomial jump events."""
    if row['kind'] in ('sphere5_edges', 'simplex3_edges', 'box3_edges'):
        assert 'step_envelope_knots' not in row
    if row['kind'] == 'sphere5_edges':
        return sphere5_edges_row(row)
    if row['kind'] == 'simplex3_edges':
        return simplex3_row(row)
    if row['kind'] == 'box3_edges':
        return box3_edges_row(row)
    if row['kind'] == 'dirichlet_uniform_edges':
        return dirichlet_uniform_row(row)
    if row['kind'] == 'product_sphere2_edges':
        return product_sphere2_edges_row(row)
    if row['kind'] in ('tilted_sphere2_edges', 'quadratic_tilt_sphere2_edges'):
        return tilted_sphere2_edges_row(row)
    if row['kind'] in ('simplex4_edges', 'simplex5_edges') and row.get('simplex_majorant_degree', 0) == 2:
        return simplex_nd_quadratic_row(row)
    rank, cost, events = row_profile(row)
    return rank, cost, {point: (delta[0], delta[1], F(0))
                        for point, delta in events.items()}
