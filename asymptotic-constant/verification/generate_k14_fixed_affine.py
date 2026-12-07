"""Reproduce the Lean joint laws for all affine and dilational fixed rows."""

import argparse
import hashlib
import json
import math
from collections import deque
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile


ENTRY = "packing-certificate/fixed-rows.json"
SHA256 = "8a544253e27b6efd07819740ecc79324a8bf365c02ec3e1692128cea9d7d564b"
SCALE = Fraction(33323, 50000)
HERE = Path(__file__).resolve().parents[1] / "lean" / "DistinctCycleLengths"


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def tree_layout(n, edges):
    adjacency = [[] for _ in range(n)]
    for i, (a, b, _, _) in enumerate(edges):
        adjacency[a].append((i, b))
        adjacency[b].append((i, a))
    queue = deque([0])
    labels = {0: 0}
    tree = []
    while queue:
        a = queue.popleft()
        for i, b in adjacency[a]:
            if b not in labels:
                labels[b] = len(labels)
                tree.append((i, labels[a]))
                queue.append(b)
    if len(labels) != n:
        raise ValueError("Disconnected graph in the fixed packing data")
    tree_ids = {i for i, _ in tree}
    other = [i for i in range(len(edges)) if i not in tree_ids]
    return tree, other, labels


def encode(index, weight, n, edges, den=None):
    tree, other, labels = tree_layout(n, edges)
    if den is None:
        den = math.lcm(*(x.denominator for edge in edges for x in edge[2:]))
    def weights(i):
        a, b = edges[i][2:]
        return f"({int(a*den)}, {int(b*den)})"
    branches = lean_list(f"({parent}, {weights(i)})" for i, parent in tree)
    chords = lean_list(f"(({labels[edges[i][0]]}, {labels[edges[i][1]]}), {weights(i)})" for i in other)
    mean_cost = sum((a+b)/2 for _, _, a, b in edges)
    profit = SCALE * weight * (2*len(other) - SCALE*mean_cost)
    row = f"  ⟨{index}, {weight.numerator}, {weight.denominator}, {den},\n    {branches},\n    {chords}⟩"
    return row, profit


def generate(archive):
    with ZipFile(archive) as bundle:
        data = bundle.read(ENTRY)
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Unexpected fixed-row input")
    rows = []
    for i, (mass, form, spec) in enumerate(json.loads(data)):
        if form == "dilation":
            n, pairs, left, right = spec
            edges = [(a, b, Fraction(left), Fraction(right)) for a, b in pairs]
        elif spec["kind"] == "affine":
            n = spec["vertices"]
            edges = [(a, b, Fraction(x), Fraction(y)) for a, b, x, y in spec["edges"]]
        else:
            continue
        rows.append(encode(i, Fraction(mass), n, edges))
    if len(rows) != 896:
        raise ValueError("Unexpected number of affine and dilational fixed rows")
    shards = []
    for first in range(0, len(rows), 64):
        name = f"V2K14FixedAffine{first//64:02}"
        shards.append(name)
        lines = ["module", "public import DistinctCycleLengths.V2K14FixedRow", "",
                 "/-! Fixed affine rows in their source order, with a spanning-tree relabelling. -/",
                 "@[expose] public section", f"namespace DistinctCycleLengths.V2K14Fixed.{name}", ""]
        chunks = []
        for j in range(first, min(first+64, len(rows)), 8):
            chunk = f"rows{(j-first)//8}"
            chunks.append(chunk)
            lines.append(f"def {chunk} : List AffineRow := [\n" + ",\n".join(r for r,_ in rows[j:j+8]) + "]\n")
            subtotal = sum(p for _,p in rows[j:j+8])
            lines += [f"theorem {chunk}_valid : {chunk}.all AffineRow.valid = true := by decide",
                      f"theorem {chunk}_gain : ({chunk}.map AffineRow.gain).sum = {subtotal} := by decide +kernel", ""]
        subtotal = sum(p for _,p in rows[first:first+64])
        lines += ["def rows := " + " ++ ".join(chunks), "",
                  "theorem valid : rows.all AffineRow.valid = true := by",
                  "  simp [rows," + ",".join(k+"_valid" for k in chunks) + "]", "",
                  f"theorem gain : (rows.map AffineRow.gain).sum = {subtotal} := by",
                  "  norm_num [rows," + ",".join(k+"_gain" for k in chunks) + "]", "",
                  "theorem count : rows.length = 64 := by decide", "",
                  f"end DistinctCycleLengths.V2K14Fixed.{name}", ""]
        yield name, "\n".join(lines)
    name = "V2K14FixedAffine"
    total = sum(p for _,p in rows)
    lines = ["module"] + ["public import DistinctCycleLengths."+s for s in shards] + [
        "", "/-! The joint graph laws and exact profit of the 896 affine and dilational fixed rows. -/",
        "@[expose] public section", "namespace DistinctCycleLengths.V2K14Fixed", "",
        "def affineRows := " + " ++ ".join(s+".rows" for s in shards), "",
        "theorem affineCount : affineRows.length = 896 := by",
        "  simp [affineRows," + ",".join(s+".count" for s in shards) + "]", "",
        "theorem affineValid : affineRows.all AffineRow.valid = true := by",
        "  simp [affineRows," + ",".join(s+".valid" for s in shards) + "]", "",
        "theorem affine_admissible : (family affineRows).Admissible := family_admissible _ affineValid", "",
        "theorem affine_profit : 2*(family affineRows).integratedRank - (family affineRows).integratedCost = ",
        f"    ({total}:ℝ) := by", "  rw [family_gain]",
        "  have h : (affineRows.map AffineRow.gain).sum = ("+str(total)+":ℚ) := by",
        "    norm_num [affineRows," + ",".join(s+".gain" for s in shards) + "]",
        "  rw [h]", "  norm_num", "", "end DistinctCycleLengths.V2K14Fixed", ""]
    yield name, "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for module, body in generate(args.archive):
        path = HERE / (module + ".lean")
        if args.check:
            if path.read_text() != body:
                raise SystemExit(f"Generated data mismatch in {path}")
        else:
            path.write_text(body)


if __name__ == "__main__":
    main()
