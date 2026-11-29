"""Verify the five-graph lower bound in certificate.tex using exact arithmetic."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def graphs():
    petersen_vertices = list(combinations(range(5), 2))
    return {
        "T": list(combinations(range(3), 2)),
        "B": [(0, 1)] * 3,
        "K": list(combinations(range(4), 2)),
        "Q": [(i, j) for i, j in combinations(range(8), 2)
              if (i ^ j) in {1, 2, 4}],
        "Pet": [(u, v) for u, v in combinations(petersen_vertices, 2)
              if set(u).isdisjoint(v)],
    }


def cycles(edges):
    vertex_count = len(set(v for edge in edges for v in edge))
    counts = Counter()
    for size in range(2, vertex_count + 1):
        for chosen in combinations(edges, size):
            neighbors = defaultdict(list)
            for u, v in chosen:
                neighbors[u].append(v)
                neighbors[v].append(u)
            if any(len(adjacent) != 2 for adjacent in neighbors.values()):
                continue
            reached = set()
            stack = [chosen[0][0]]
            while stack:
                u = stack.pop()
                if u not in reached:
                    reached.add(u)
                    stack.extend(neighbors[u])
            if len(reached) == len(neighbors):
                counts[size] += 1
    return len(edges) - vertex_count + 1, counts


def printed_rows(table_path):
    tex = table_path.read_text(encoding="utf-8")
    table = tex.split("% BEGIN FIVE-GRAPH CERTIFICATE\n")[1].split(
        "% END FIVE-GRAPH CERTIFICATE")[0]
    for line in table.splitlines():
        assert line.endswith(r"\\")
        cells = [cell.strip() for cell in line[:-2].split("&")]
        assert len(cells) == 8
        for i in (0, 4):
            name, left, right, density = cells[i:i + 4]
            if name:
                yield (name, Fraction(left) / 80, Fraction(right) / 80,
                       Fraction(density) / 10000)
            else:
                assert not any((left, right, density))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path,
                        default=Path(__file__).with_name("certificate.tex"),
                        help="file containing the marked five-graph table")
    table_path = parser.parse_args().table
    if not __debug__:
        parser.error("verification requires Python assertions; run without -O")
    templates = graphs()
    spectra = {name: cycles(edges) for name, edges in templates.items()}
    expected = {
        "T": {3: 1}, "B": {2: 3}, "K": {3: 4, 4: 3},
        "Q": {4: 6, 6: 16, 8: 6}, "Pet": {5: 12, 6: 10, 8: 15, 9: 20},
    }
    assert all(spectra[name][1] == counts for name, counts in expected.items())
    rows = list(printed_rows(table_path))
    rank = cost = Fraction(0)
    changes = defaultdict(Fraction, {Fraction(0): Fraction(0)})
    for name, u, v, w in rows:
        assert 0 <= u < v and w > 0
        graph_rank, histogram = spectra[name]
        rank += graph_rank * w * (v - u)
        cost += graph_rank * w * (v * v - u * u) / 2
        for size, count in histogram.items():
            length = Fraction(size * graph_rank, len(templates[name]))
            changes[length * u] += w * count / length
            changes[length * v] -= w * count / length

    height = maximum = Fraction(0)
    for endpoint in sorted(changes):
        height += changes[endpoint]
        assert 0 <= height <= 1
        maximum = max(maximum, height)
    assert (len(rows), len(changes) - 1, maximum, height) == (18, 53, 1, 0)
    assert rank == Fraction(969991, 800000)
    assert cost == Fraction(614361, 1024000)
    ratio = rank ** 2 / cost
    profit = 4 * (rank - cost)
    assert profit - Fraction(49, 20) == Fraction(687, 6400000)
    assert ratio >= profit > Fraction(49, 20) > Fraction(22, 9)
    print(f"{len(rows)} rows, {len(changes) - 1} intervals, maximum density {maximum}")
    print(f"R = {rank}, M = {cost}, 4(R-M) = {profit}")


if __name__ == "__main__":
    main()
