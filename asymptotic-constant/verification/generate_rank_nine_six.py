"""Generate the two-weight certificate for the unique six-vertex rank-nine graph."""
import argparse
from itertools import combinations, permutations
from pathlib import Path

from generate_c8_diagrams import HERE, encode
from generate_kernel_reserve_charts import chart_code, lean_list


def cycle_records(edges):
    indices = {frozenset(edge): i for i, edge in enumerate(edges)}
    records = []
    for length in range(3, 7):
        for vertices in combinations(range(6), length):
            # Start at the least vertex and choose one of the two orientations.
            for tail in permutations(vertices[1:]):
                if tail[0] > tail[-1]:
                    continue
                cycle = (vertices[0], *tail)
                pairs = [frozenset((v, cycle[(j + 1) % length])) for j, v in enumerate(cycle)]
                if any(pair not in indices for pair in pairs):
                    continue
                trail = [(indices[pair], v) for pair, v in zip(pairs, cycle)]
                mask = sum(1 << e for e, _ in trail)
                walk = ((length - 1) << 107) + sum(
                    (e + (v << 5)) << (111 + 9*j) for j, (e, v) in enumerate(trail)
                )
                records.append((mask, 7 if length == 3 else 1, walk))
    return sorted(records)


def generate(path):
    edges = [edge for edge in combinations(range(6), 2) if edge != (0, 1)]
    graph = int(encode(0, [list(edge) for edge in edges])[::-1], 16)
    records = cycle_records(edges)
    assert len(records) == 133 and sum(w == 7 for _, w, _ in records) == 16
    rows = ",".join(f"({m},{w})" for m, w, _ in records)
    walks = lean_list([c for _, _, c in records])
    body = [
        "module", "public import DistinctCycleLengths.V2KernelReserveArithmetic", "",
        "/-! The six-vertex graph has every edge except {0,1}. Each triangle has",
        "weight 7/66 and every longer cycle has weight 1/66. -/",
        "@[expose] public section",
        "namespace DistinctCycleLengths.V2.TwoState.Hull.Census.Six",
        "open ReserveRows", "set_option maxRecDepth 64000", "set_option maxHeartbeats 4000000", "",
        f"def graph : Nat := {graph}", f"def rows : List (Nat × Nat) := [{rows}]",
        f"def walks : List Nat := {walks}", f"def chart : Chart := {chart_code(edges)}", "",
        "theorem support : supportCheck graph 66 rows walks = true := by decide +kernel",
        "theorem topology : topologyCheck (packedEndpoints graph) chart = true := by decide +kernel",
        "theorem mass : rows.all (fun p => ReserveArithmetic.massOK 66 p.2) = true := by decide +kernel",
        "theorem odd : Walsh.good (chart.indices 14) 66 rows = true := by decide +kernel",
        "theorem score : 20000000 ≤ (rows.map (fun p => ReserveArithmetic.lowerHeight 66 p.2)).sum := by decide +kernel",
        "", "end DistinctCycleLengths.V2.TwoState.Hull.Census.Six", "",
    ]
    path.write_text("\n".join(body))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE.parent / "lean/DistinctCycleLengths/V2KernelSixSource.lean")
    generate(parser.parse_args().out)
