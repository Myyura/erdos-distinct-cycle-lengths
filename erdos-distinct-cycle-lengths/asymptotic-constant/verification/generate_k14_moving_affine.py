"""Reproduce the physical metric, mass, rank and cost of every moving affine row."""

import argparse
import hashlib
import json
from fractions import Fraction as F
from zipfile import ZipFile

from generate_k14_fixed_affine import encode, HERE, SCALE


ENTRY = "packing-certificate/moving-rows.json"
SHA256 = "96c466caa0ca24fa10ff9e2159a62727ad396a86559ab09d330f30a643fd7ee3"
SHARD_SIZE = 128


def generate(archive):
    with ZipFile(archive) as z:
        data = z.read(ENTRY)
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Unexpected moving-row source.")
    rows = []
    for i, (mass, kind, spec) in enumerate(json.loads(data)):
        if kind != "g":
            continue
        labels = {v:k for k,v in enumerate(sorted({v for a,b,_,_ in spec for v in (a,b)}))}
        n = len(labels)
        # The shared row type scales both input length and input mass by SCALE.
        edges = [(labels[a], labels[b], F(l,320), F(h,320)) for a,b,l,h in spec]
        m = F(mass)
        record, gain = encode(i, m/SCALE, n, edges)
        rows.append((record, gain, m*(len(edges)+1-n)))
    if len(rows) != 3106:
        raise ValueError("Unexpected moving affine row count.")
    shards = []
    for s in range(0, len(rows), SHARD_SIZE):
        block = rows[s:s+SHARD_SIZE]
        name = f"V2K14MovingAffine{s//SHARD_SIZE:02}"
        shards.append(name)
        lines = ["module", "public import DistinctCycleLengths.V2K14MovingRow", "",
                 "/-! Generated from the moving affine rows, preserving source row numbers. -/",
                 "@[expose] public section", f"namespace DistinctCycleLengths.V2K14Moving.{name}",
                 "open V2K14Fixed", ""]
        parts = []
        for k in range(0,len(block),8):
            chunk = block[k:k+8]
            part = f"part{k//8}"
            parts.append(part)
            lines += [f"def {part} : List AffineRow := [\n" + ",\n".join(r for r,_,_ in chunk) + "]",
                      f"theorem {part}Valid : {part}.all AffineRow.valid = true := by decide",
                      f"theorem {part}Gain : ({part}.map AffineRow.gain).sum = {sum(v for _,v,_ in chunk)} := by decide +kernel",
                      f"theorem {part}Rank : ({part}.map rankMass).sum = {sum(v for _,_,v in chunk)} := by decide +kernel", ""]
        lines += ["def rows := " + " ++ ".join(parts), "",
                  "set_option maxRecDepth 4000 in", f"theorem count : rows.length = {len(block)} := by decide", "",
                  "theorem valid : rows.all AffineRow.valid = true := by", "  simp [rows," + ",".join(p+"Valid" for p in parts) + "]", ""]
        for field, fun, n, label in [("gain","AffineRow.gain",1,"Gain"),("rank","rankMass",2,"Rank")]:
            lines += [f"theorem {field} : (rows.map {fun}).sum = {sum(t[n] for t in block)} := by",
                      "  norm_num [rows," + ",".join(p+label for p in parts) + "]",""]
        lines += [f"end DistinctCycleLengths.V2K14Moving.{name}",""]
        yield name,"\n".join(lines)
    lines = ["module",*["public import DistinctCycleLengths."+s for s in shards],"",
             "/-! The actual connected affine graph laws for the entire moving layer. -/",
             "@[expose] public section","namespace DistinctCycleLengths.V2K14Moving","open V2K14Fixed","",
             "def rows := " + " ++ ".join(s+".rows" for s in shards), "",
             "theorem count : rows.length = 3106 := by", "  simp [rows," + ",".join(s+".count" for s in shards) + "]","",
             "theorem valid : rows.all AffineRow.valid = true := by", "  simp [rows," + ",".join(s+".valid" for s in shards) + "]","",
             "theorem admissible : (family rows).Admissible := family_admissible rows valid",""]
    for field, fun, n in [("gain","AffineRow.gain",1),("rank","rankMass",2)]:
        lines += [f"theorem {field} : (rows.map {fun}).sum = {sum(t[n] for t in rows)} := by",
                  "  norm_num [rows," + ",".join(s+"."+field for s in shards) + "]",""]
    rank = sum(t[2] for t in rows)
    gain = sum(t[1] for t in rows)
    lines += [f"theorem integrated_rank : (family rows).integratedRank = ({rank}:ℝ) := by",
              "  rw [family_rank, rank]", "  norm_num", "",
              f"theorem integrated_cost : (family rows).integratedCost = ({2*rank-gain}:ℝ) := by",
              "  have h := family_gain rows", "  rw [integrated_rank, gain] at h","  norm_num at h ⊢","  linarith","",
              f"theorem profit : 2*(family rows).integratedRank - (family rows).integratedCost = ({gain}:ℝ) := by",
              "  rw [family_gain, gain]", "  norm_num", "", "end DistinctCycleLengths.V2K14Moving",""]
    yield "V2K14MovingAffine","\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, body in generate(args.archive):
        p = HERE / (name + ".lean")
        if args.check:
            if p.read_text() != body:
                raise SystemExit(f"Generated data mismatch in {p}")
        else:
            p.write_text(body)


if __name__ == "__main__":
    main()
