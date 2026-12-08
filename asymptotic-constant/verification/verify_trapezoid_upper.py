"""Rational upper area bound for Appendix B using chords of a convex function.

Run with Python 3. The optional integer argument is the reciprocal mesh width.
The graph verification and the structure theorem are upstream.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

SCALE = 10**29
TICKS = (111833, 12735, 8736, 75869, 51971)
BUDGET = 222876
BUNDLE = Path(__file__).resolve().parent / "inputs" / "two-state-certificate.zip"
DIGEST = 'b86f10c4c193a4e343824d8bb19abf056c7c7b2f54cb27a73758f49924ad9775'


def finite_hull(two_state):
    mu, generators, lam = two_state.config()
    deficits = two_state.DSET(generators, mu, lam)
    assert lam >= 0 and len(deficits) == len(TICKS)
    assert all(F(tick, 10**6) <= deficit for tick, deficit in zip(TICKS, deficits))
    assert F(BUDGET, 10**6) < two_state.DE <= F(BUDGET + 1, 10**6)
    assert all(0 < w <= F(1, 2) for state in generators for w, _ in state)
    identity = F(1, 2), F(4, 3)
    heights = {F(0): F(0), F(1): F(2)}
    retained = 0

    def visit(i, budget, first, second):
        nonlocal retained
        if i == len(TICKS):
            w = mu[0] * first[0] + mu[1] * second[0]
            h = mu[0] * first[1] + mu[1] * second[1]
            heights[w] = max(heights.get(w, h), h)
            retained += 1
            return
        while budget >= 0:
            visit(i + 1, budget, first, second)
            first = two_state.star(first, generators[0][i])
            second = two_state.star(second, generators[1][i])
            budget -= TICKS[i]

    visit(0, BUDGET, identity, identity)
    hull = two_state.hull(heights.items())
    assert retained == 805 and len(hull) == 72
    return hull


def grid_hull(hull, k):
    # A rounded line c-d*j over the integer grid is measured in units 1/(k*SCALE).
    # Keep its first maximizing index in the envelope on j >= 0.
    lines, starts = [], []
    for w, h in reversed(hull):
        c, d = ceil(h * SCALE) * k, floor(w * SCALE)
        while lines:
            c_old, d_old = lines[-1]
            assert d_old > d
            j = ceil(F(c_old - c, d_old - d))
            if j > starts[-1]:
                break
            lines.pop()
            starts.pop()
        if not lines:
            j = 0
        lines.append((c, d))
        starts.append(j)
    return lines, starts


def bound(hull, k, numerics):
    T = max(ceil(h / w) for w, h in hull if w) + 1
    assert T == 33
    intervals = k * T
    lines, starts = grid_hull(hull, k)
    exp_height = ceil(numerics.exponential(F(0))[1] * SCALE)
    ratio = ceil(SCALE * numerics.exp(-1 / (k * numerics.AU))[1])
    # exp_height/SCALE >= E(j/k) by induction. AU bounds a from above.
    total = 0
    covered = 0
    for i, (c, d) in enumerate(lines):
        start = starts[i]
        stop = min(intervals + 1, starts[i + 1] if i + 1 < len(lines) else intervals + 1)
        if start >= stop:
            continue
        assert start == covered
        value = c - start * d
        for j in range(start, stop):
            upper = max(k * exp_height, value)
            total += upper
            if j == 0:
                first = upper
            if j == intervals:
                last = upper
                break
            value -= d
            exp_height = (exp_height * ratio + SCALE - 1) // SCALE
        covered = stop
    assert covered == intervals + 1
    bulk = F(2 * total - first - last, 2 * k * k * SCALE)
    tail = numerics.AU * F(exp_height, SCALE)
    return bulk + tail


def main():
    if not __debug__:
        raise ValueError('Assertions must be enabled.')
    if sha256(BUNDLE.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit('Unexpected two-state certificate archive.')
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 2**16
    assert k > 0
    with TemporaryDirectory() as scratch, ZipFile(BUNDLE) as z:
        # Read the original generator parameters and directed exp/log arithmetic.
        for name in ['source.py', 'diagonal.py', 'integration.py', 'two_state.py',
                     'kernel-replay.pyz', 'parameters.json']:
            (Path(scratch) / name).write_bytes(z.read('two-state-certificate/' + name))
        sys.path.insert(0, scratch)
        import two_state
        import integration
        area = bound(finite_hull(two_state), k, integration)
    top = ceil(area * 10**16)
    print(f"805 products, 72 hull points, {33*k} trapezoids on [0,33].")
    print(f"Area <= {top // 10**16}.{top % 10**16:016d}")
    assert area < F('1.5766')**2
    if k == 2**16:
        assert area <= F('2.4856437801253596')
        assert area < F('1.57659245849')**2


if __name__ == '__main__':
    main()
