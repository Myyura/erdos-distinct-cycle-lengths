"""Independently bound the physical marginals of all 71 nonlinear fixed laws."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
from itertools import combinations
from math import comb, factorial, isqrt, lcm, prod
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent / "generators"))
from generate_residual_packing import ARCHIVE, DIGEST


def cycle_parameters(row):
    """Walk simple cycles from their least vertex, keeping the edge identities."""
    n = row["vertices"]
    edges = row["edges"]
    weights = [tuple(map(F, e[2:])) for e in edges]
    denominator = lcm(*(x.denominator for w in weights for x in w))
    integers = [tuple(int(x * denominator) for x in w) for w in weights]
    adjacency = [[] for _ in range(n)]
    for i, (a, b, *_) in enumerate(edges):
        adjacency[a].append((b, i))
        adjacency[b].append((a, i))
    counts = Counter()
    for root in range(n):
        def walk(v, visited, first, last, totals):
            for w, edge in adjacency[v]:
                if edge == last:
                    continue
                if w == root and edge > first:
                    counts[tuple(a+b for a, b in zip(totals, integers[edge]))] += 1
                elif w > root and w not in visited:
                    walk(w, visited | {w}, first, edge,
                         tuple(a+b for a, b in zip(totals, integers[edge])))
        for v, edge in adjacency[root]:
            if v > root:
                walk(v, {root, v}, edge, edge, integers[edge])
    return {tuple(F(x, denominator) for x in xs): count for xs, count in counts.items()}


def spline(knots, left, right):
    """Cox--de Boor recurrence, as a polynomial in the original length variable."""
    dimension = len(knots) - 1
    mid = (left + right) / 2
    basis = [[F(a <= mid < b)] for a, b in zip(knots, knots[1:])]
    for k in range(1, dimension):
        next_basis = []
        for i in range(len(basis) - 1):
            coefficients = [F(0)] * (k + 1)
            for poly, lo, hi, sign, offset in (
                (basis[i], knots[i], knots[i+k], 1, -knots[i]),
                (basis[i+1], knots[i+1], knots[i+k+1], -1, knots[i+k+1]),
            ):
                if lo == hi:
                    continue
                for j, coefficient in enumerate(poly):
                    value = coefficient / (hi - lo)
                    coefficients[j] += offset * value
                    coefficients[j+1] += sign * value
            next_basis.append(coefficients)
        basis = next_basis
    return [q * dimension / (knots[-1] - knots[0]) for q in basis[0]]


def bernstein(poly, lo, hi):
    """Bernstein coefficients of poly(lo + (hi-lo)t) on the unit interval."""
    degree = len(poly) - 1
    power = [sum(poly[k] * comb(k, j) * lo**(k-j) for k in range(j, degree+1)) *
             (hi-lo)**j for j in range(degree+1)]
    return [sum(power[j] * F(comb(i, j), comb(degree, j)) for j in range(i+1))
            for i in range(degree+1)]


def nonnegative(controls, depth=0):
    if min(controls) >= 0:
        return True
    if min(controls[0], controls[-1]) < 0 or depth == 24:
        return False
    left, right = [controls[0]], [controls[-1]]
    while len(controls) > 1:
        controls = [(a+b)/2 for a, b in zip(controls, controls[1:])]
        left.append(controls[0])
        right.append(controls[-1])
    return nonnegative(left, depth+1) and nonnegative(list(reversed(right)), depth+1)


def radius(vector, denominator):
    square = sum(q*q for q in vector)
    scaled = square * denominator**2
    if not square:
        return F(0), F(0)
    k = isqrt(scaled.numerator // scaled.denominator)
    if k == 0:
        raise ValueError("A nonzero projected radius lacks a positive lower bound.")
    high = F(k + (k*k != scaled), denominator)
    # Both bounds are rigorous since square/high <= sqrt(square).
    return max(F(k, denominator), square/high), high


def uniform_sum(center, radii, mass=F(1)):
    """Inclusion-exclusion for a box cut by a half-space, differentiated once."""
    radii = [r for r in radii if r]
    if not radii:
        raise ValueError("A constant projection has an atom.")
    k = len(radii) - 1
    widths = [2*r for r in radii]
    first = center - sum(radii)
    jumps = Counter()
    for size in range(len(widths)+1):
        for subset in combinations(widths, size):
            jumps[first + sum(subset)] += (-1)**size
    coeff = [F(0)]*(k+1)
    scale = mass / (factorial(k)*prod(widths))
    points = sorted(jumps)
    for a, b in zip(points, points[1:]):
        for i in range(k+1):
            coeff[i] += scale*jumps[a]*comb(k, i)*(-a)**(k-i)
        yield a, b, tuple(coeff)


def segments(row, values):
    kind = row["kind"]
    if kind.startswith("simplex"):
        knots = sorted(values)
        if knots[0] == knots[-1]:
            raise ValueError("A constant simplex projection has an atom.")
        pts = sorted(set(knots))
        for a, b in zip(pts, pts[1:]):
            yield a, b, spline(knots, a, b)
        return
    center, *vector = values
    if kind == "box3_edges":
        yield from uniform_sum(center, [abs(q) for q in vector])
        return
    if kind == "product_sphere2_edges":
        pairs = [radius(v, row["envelope_den"]) for v in (vector[:3], vector[3:])]
        active = [(a, b) for a, b in pairs if a]
        yield from uniform_sum(center, [b for a, b in active], prod(b/a for a, b in active))
        return
    low, high = radius(vector, row["envelope_den"])
    if not low:
        raise ValueError("A constant spherical projection has an atom.")
    left, right = center-high, center+high
    if kind == "sphere_edges":
        yield left, right, (1/(2*low),)
    elif kind == "sphere5_edges":
        factor = 3/(4*low)
        yield left, right, (factor*(1-center**2/high**2), factor*2*center/high**2,
                            -factor/high**2)
    elif kind == "tilted_sphere2_edges":
        tilt = tuple(map(F, row["tilt"]))
        if sum(q*q for q in tilt) > 1:
            raise ValueError("The tilt is not a probability density.")
        slope = sum(x*y for x, y in zip(tilt, vector)) / sum(x*x for x in vector)
        if slope > 0:
            left = max(left, center-1/slope)
        elif slope < 0:
            right = min(right, center-1/slope)
        yield left, right, ((1-center*slope)/(2*low), slope/(2*low))
    else:
        raise ValueError(f"Unknown projection: {kind}")


def check(row, published):
    counts = cycle_parameters(row)
    events = defaultdict(lambda: [F(0)] * 5)
    for values, count in counts.items():
        for a, b, coefficients in segments(row, values):
            for j, q in enumerate(coefficients):
                events[a][j] -= count * q
                events[b][j] += count * q
    for t, coefficients in published.items():
        if not isinstance(coefficients, (tuple, list)):
            coefficients = (coefficients,)
        for j, q in enumerate(coefficients):
            events[t][j] += q
    points = sorted(events)
    gap = [F(0)] * 5
    for a, b in zip(points, points[1:]):
        gap = [x+y for x, y in zip(gap, events[a])]
        if not nonnegative(bernstein(gap, a, b)):
            raise ValueError(f"The upper density on [{a}, {b}] lacks a valid comparison.")
    if any(a+b for a, b in zip(gap, events[points[-1]])):
        raise ValueError("The density difference persists above the last knot.")
    return sum(counts.values()), len(points)-1


def main():
    if not __debug__ or sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Use the pinned packing archive and Python without -O.")
    with tempfile.TemporaryDirectory() as scratch, ZipFile(ARCHIVE) as archive:
        archive.extractall(scratch)
        directory = Path(scratch) / "packing-certificate"
        sys.path.insert(0, str(directory))
        import fixed
        data = json.loads((directory / "fixed-rows.json").read_text())
        by_kind = Counter()
        cycles = intervals = 0
        for source, (_, kind, row) in enumerate(data):
            if kind == "dilation" or row["kind"] in {"affine", "k3m", "tetra_anisotropic"}:
                continue
            _, _, envelope = fixed.law(kind, row)
            try:
                nc, ni = check(row, envelope)
            except ValueError as exc:
                raise ValueError(f"Fixed source {source} ({row['kind']}): {exc}") from exc
            cycles += nc
            intervals += ni
            by_kind[row["kind"]] += 1
        if by_kind != {"simplex_edges": 9, "simplex3_edges": 18, "simplex5_edges": 3,
                       "sphere_edges": 16, "sphere5_edges": 18, "tilted_sphere2_edges": 1,
                       "box3_edges": 5, "product_sphere2_edges": 1}:
            raise ValueError(f"Unexpected fixed laws: {by_kind}.")
        print("Input SHA-256:", DIGEST)
        print("Fixed marginal laws by family:", sorted(by_kind.items()))
        print("Physical simple cycles with multiplicity:", cycles)
        print("Common intervals checked with exact Bernstein bounds:", intervals)


if __name__ == "__main__":
    main()
