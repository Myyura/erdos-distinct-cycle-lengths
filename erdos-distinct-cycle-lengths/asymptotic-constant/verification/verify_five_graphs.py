"""Verify the five-graph lower bound in baseline-bounds.tex using exact arithmetic."""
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


def marked_table(tex, name):
    start, end = f"% BEGIN {name}\n", f"% END {name}"
    assert tex.count(start) == tex.count(end) == 1
    before, marked = tex.split(start)
    table, _ = marked.split(end)
    header = "".join(before.rstrip().splitlines()[-2].split())
    rows = []
    for line in table.splitlines():
        assert line.endswith(r"\\")
        rows.append([cell.strip() for cell in line[:-2].split("&")])
    return header, rows


def printed_rows(tex, templates, spectra):
    header, rows = marked_table(tex, "FIVE-GRAPH CERTIFICATE")
    current = header == r"$H$&$2000u$&$2000v$&$w$\\"
    legacy_header = r"\(H\)&\(A\)&\(B'\)&\(N\)"
    assert current or header == legacy_header + "&" + legacy_header + r"\\"
    if current:
        heading, entries = marked_table(tex, "FIVE-GRAPH MULTIPLICITIES")
        assert heading == r"$H$&$e_H$&$r_H$&$(s,m_{H,s})$\\"
        assert sorted(row[0] for row in entries) == sorted(templates)
        for name, edge_count, rank, counts in entries:
            r, histogram = spectra[name]
            assert int(edge_count) == len(templates[name]) and int(rank) == r
            pairs = ",".join(f"({s},{m})" for s, m in sorted(histogram.items()))
            assert counts == f"${pairs}$"
    for cells in rows:
        if current:
            name, left, right, density = cells
            assert density.startswith("$") and density.endswith("$")
            yield (name, Fraction(int(left), 2000), Fraction(int(right), 2000),
                   Fraction(density[1:-1]))
        else:
            assert len(cells) == 8
            for i in (0, 4):
                name, left, right, density = cells[i:i + 4]
                yield (name, Fraction(int(left), 80), Fraction(int(right), 80),
                       Fraction(int(density), 10000))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path,
                        default=Path(__file__).resolve().parent / "inputs" / "five-graph-table.tex",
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
    rows = list(printed_rows(table_path.read_text(encoding="utf-8"), templates, spectra))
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

    height = Fraction(0)
    endpoints = sorted(changes)
    heights = []
    for endpoint in endpoints:
        height += changes[endpoint]
        assert 0 <= height <= 1
        heights.append(height)
    maximum = max(heights)
    assert maximum == 1 and height == 0
    ratio = rank ** 2 / cost
    profit = 4 * (rank - cost)
    if len(rows) == 9:
        assert len(endpoints) == 25 and endpoints[-1] == Fraction(81, 25)
        assert endpoints[:3] == [0, Fraction(13, 20), Fraction(9, 10)]
        assert heights[:2] == [1, 1] and max(heights[2:-1]) == Fraction(1144, 1149)
        assert rank == Fraction(281789, 229800) and cost == Fraction(23504871, 38300000)
        assert profit - Fraction(49, 20) == Fraction(3637, 28725000)
    else:
        assert (len(rows), len(endpoints)) == (18, 54)
        assert rank == Fraction(969991, 800000) and cost == Fraction(614361, 1024000)
        assert profit - Fraction(49, 20) == Fraction(687, 6400000)
    assert ratio >= profit > Fraction(49, 20) > Fraction(22, 9)
    print(f"{len(rows)} rows, {len(changes) - 1} intervals, maximum density {maximum}")
    print(f"R = {rank}, M = {cost}, 4(R-M) = {profit}")


if __name__ == "__main__":
    main()
