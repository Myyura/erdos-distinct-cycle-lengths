"""Replay the shortened Proposition 7.1 witness using only the published inputs."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate, permutations
from math import ceil, floor, isqrt
from pathlib import Path
from zipfile import ZipFile
import json
import sys
import tempfile


ARCHIVE = Path(__file__).resolve().parent / "inputs" / "packing-certificate.zip"
DIGEST = "5e1a98df2d05ae433db8150a68e04ad32819e843ed70bf8ee92210246bd9be1a"
TARGET = F(78575022392735110572620807124652450667,
           31665934879948800000000000000000000000)
OMIT = {"tilted_sphere2_edges", "product_sphere2_edges", "simplex5_edges"}
PRECISION = 10**26
SCALE = F(199949, 200000)


def cube_as_simplices(row, profiles):
    """Order the three uniform coordinates and mix the six tetrahedra equally."""
    events = defaultdict(lambda: [F(0), F(0), F(0)])
    mean_cost = F(0)
    for order in permutations(range(3)):
        edges = []
        for u, v, center, *vector in row["edges"]:
            center = F(center)
            vector = list(map(F, vector))
            corners = list(accumulate((2 * vector[i] for i in order),
                                      initial=center - sum(vector)))
            edges.append([u, v, *corners])
        cost = sum(sum(edge[2:]) for edge in edges) / 4
        simplex = dict(vertices=row["vertices"], rank=row["rank"], cost=cost, edges=edges)
        rank, cost, jumps = profiles.simplex3_row(simplex)
        mean_cost += cost / 6
        for knot, coefficients in jumps.items():
            for i, value in enumerate(coefficients):
                events[knot][i] += value / 6
    assert mean_cost == F(row["cost"])
    return row["rank"], mean_cost, {k: v for k, v in events.items() if any(v)}


def check(source):
    sys.path.insert(0, str(source))
    import fixed
    import moving

    initial_rank = initial_profit = F(0)
    moving_delta = Counter()
    moving_rows = json.loads((source / "moving-rows.json").read_text())
    for amount, kind, row in moving_rows:
        assert kind in {"g", "t"} and F(amount) > 0
        rank, cost, bands = moving.graph(row) if kind == "g" else moving.tetr(row)
        mass = F(amount)
        initial_rank += mass * rank
        initial_profit += mass * (2 * rank - cost)
        for (left, right), count in bands.items():
            assert 0 < left < right <= fixed.JFINAL
            load = ceil(mass * count * moving.Q / (moving.u * (right - left)))
            moving_delta[left] += load
            moving_delta[right] -= load
    loads = list(accumulate(moving_delta[i] for i in range(fixed.JFINAL + 1)))
    assert len(moving_rows) == 3150 and loads[-1] == 0

    events = defaultdict(lambda: [0, 0, 0])
    lam = fixed.lam
    retained = Counter()
    for amount, kind, row in json.loads((source / "fixed-rows.json").read_text()):
        name = kind if kind == "dilation" else row["kind"]
        if name in OMIT:
            continue
        retained[name] += 1
        mass = F(amount)
        assert mass > 0
        if name == "box3_edges":
            rank, cost, jumps = cube_as_simplices(row, fixed.profiles)
        else:
            rank, cost, jumps = fixed.law(kind, row)
        initial_rank += lam * mass * rank
        initial_profit += lam * mass * (2 * rank - lam * cost)
        for left, right, *coefficients in fixed.rpoly(jumps):
            assert 0 <= left < right <= fixed.T / lam
            for i, value in enumerate(coefficients):
                upper = ceil(fixed.M * mass * value)
                events[left][i] += upper
                events[right][i] -= upper
    assert sum(retained.values()) == 964 and retained["box3_edges"] == 5

    reservoir_left, reservoir_right = F(4, 3), F(403, 300)
    knots = set(events) | {F(i, 320) for i in range(fixed.JFINAL + 1)}
    knots.update((reservoir_left / lam, reservoir_right / lam))
    last_station = floor(3 * fixed.T / 2) - 1
    knots.update(F(2 * i, 3) / lam for i in range(2, last_station + 2))
    knots = sorted(knots)
    assert knots[0] == 0 and knots[-1] == fixed.T / lam
    a = b = c = rank_sum = profit_sum = demand = supply = 0
    for left, right in zip(knots, knots[1:]):
        da, db, dc = events[left]
        a, b, c = a + da, b + db, c + dc
        moving_load = F(loads[floor(320 * left)], moving.Q)

        def residual(t):
            return 1 - moving_load - (a + t * (b + t * c)) / fixed.M

        mid = (left + right) / 2
        y0, ym, y1 = map(residual, (left, mid, right))
        assert 0 <= min(y0, y1) <= max(y0, y1) <= 1
        if c:
            vertex = F(-b, 2 * c)
            if left < vertex < right:
                assert 0 <= residual(vertex) <= 1
        width = (right - left) * lam
        # Exact Simpson integration of a quadratic and its first moment.
        m0 = width * (y0 + 4 * ym + y1) / 6
        m1 = width * lam * (left * y0 + 4 * mid * ym + right * y1) / 6
        j = max(0, floor(3 * mid * lam / 2) - 1)
        power = 2**j
        rank_sum += floor(PRECISION * F(3 + j, 3 * power) * m0)
        profit_sum += floor(PRECISION * ((2 + F(2 * j, 3)) * m0 - m1) / power)
        if j >= 2:
            demand += ceil(PRECISION * j * m0 / power)
        if reservoir_left <= lam * left and lam * right <= reservoir_right:
            supply += floor(PRECISION * m0)
    assert all(v + delta == 0 for v, delta in zip((a, b, c), events[knots[-1]]))
    assert 0 <= demand <= supply
    rank_lower = initial_rank + F(rank_sum, PRECISION)
    profit_lower = initial_profit + F(profit_sum, PRECISION)
    score = SCALE**2 * profit_lower + 2 * SCALE * (1 - SCALE) * rank_lower
    assert 0 < SCALE < 1 and score > TARGET
    root = isqrt(floor(score * 10**30))
    assert score > F(root, 10**15)**2
    print(f"{sum(retained.values())} fixed rows, {len(moving_rows)} moving rows, "
          f"{len(knots) - 1} integration intervals")
    print(f"demand <= {F(demand, PRECISION)}, supply >= {F(supply, PRECISION)}")
    print(f"rank >= {floor(rank_lower * 10**20)}/10^20")
    print(f"profit >= {floor(profit_lower * 10**20)}/10^20")
    print(f"scale = {SCALE}, rescaled profit > original L")
    print(f"C > {root // 10**15}.{root % 10**15:015d}")


if __name__ == "__main__":
    if not __debug__ or sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Run without -O and with the pinned packing-certificate.zip.")
    with tempfile.TemporaryDirectory() as tmp:
        with ZipFile(ARCHIVE) as archive:
            archive.extractall(tmp)
        check(Path(tmp) / "packing-certificate")
