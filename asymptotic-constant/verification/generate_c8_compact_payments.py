"""Generate Lean proofs of two-state payments on the diagonal catalogue.

Each positive cycle weight uses the common denominator of its graph. The two
adjacent certified knots at that weight supply an intercept, rounded down in
units of 10^-10. Each integer record also carries the edge mask and a cyclic
ordering of the physical edges and vertices. V2C8Raw.check verifies these
records in Lean, including the unit load at each physical edge and the sum of
intercepts required by the rank.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as F
from pathlib import Path

from generate_c8_diagrams import catalogue_partition, encode, HERE
from generate_c8_kernels import walk
from generate_c8_scalar_grid import grid, OUT, SCALE


def prepare(points):
    weights = [p[0] for p in points]
    # On one segment the lower height in 10^-10 units is (a*w+b)/c.
    lines = []
    for (x,h,*_), (y,k,*_) in zip(points,points[1:]):
        slope = (k-h)/(y-x)
        offset = h-slope*x
        a = slope.numerator*offset.denominator
        b = offset.numerator*slope.denominator
        c = slope.denominator*offset.denominator
        lines.append((a,b,c))
    return weights,lines


def tickets(record, mesh, keep_paths):
    edges, den, rows = record
    xs,lines=mesh
    units=0
    packed=[]
    for mask,num in sorted(rows):
        if not num:
            continue
        w = F(num, den)
        if not xs[0] <= w <= xs[-1]:
            raise ValueError(f"cycle weight {w} lies outside the certified knot interval")
        i=max(0,bisect_left(xs,w)-1)
        a,b,c=lines[i]
        h=(a*num+b*den)//(c*den)
        units+=h
        if keep_paths:
            ids,start,steps=walk(edges,mask)
            if not (len(ids)==len(steps)<16 and max(ids)<21 and start<16 and mask<1<<21
                    and num<1<<40 and h<1<<35 and i<98):
                raise ValueError("record exceeds its field width")
            # Each nine-bit step contains its physical edge and its starting vertex.
            current = start
            trail = 0
            for j,(edge,successor) in enumerate(steps):
                trail |= (edge+(current<<5)) << (9*j)
                current = successor
            assert current==start
            packed.append(mask+(num<<21)+(i<<61)+(h<<68)+(start<<103)+((len(steps)-1)<<107)+(trail<<111))
    rank=len(edges)-max(max(edge) for edge in edges)
    if units<2*rank*SCALE:
        raise ValueError(f"insufficient scalar budget: {units} < {2*rank*SCALE}")
    return packed,units-2*rank*SCALE


def generate_group(out, group_id, records, mesh):
    start = 25*group_id
    name = f"V2C8CatalogueGroup{group_id:03d}"
    text = ["module", "public import DistinctCycleLengths.V2C8CatalogueIndex", "",
            "/-! Physical edge lists, rational cycle weights and cyclic vertex orders for",
            f"positions {start} through {start+24} of the diagonal catalogue. -/",
            "namespace DistinctCycleLengths.V2C8Raw", "set_option maxRecDepth 64000",
            "set_option maxHeartbeats 8000000", ""]
    for index, record in records[start:start+25]:
        edges,den,_ = record
        numbers,_ = tickets(record,mesh,True)
        g=int(encode(index,edges)[::-1],16)
        text.append(f"private def cells{index} : List Nat := [")
        text.extend("  "+str(x)+("," if j<len(numbers)-1 else "]")
                    for j,x in enumerate(numbers))
        text.extend((f"private theorem paid{index} : Witness {g} :=",
                     f"  ⟨{den},cells{index},by decide +kernel⟩",""))
    text.extend((f"public theorem group{group_id:03d} : Group {group_id} := by",
                 "  intro i","  fin_cases i"))
    text.extend(f"  · exact paid{index}" for index,_ in records[start:start+25])
    text.extend(("", "end DistinctCycleLengths.V2C8Raw", ""))
    out.joinpath(name+".lean").write_text("\n".join(text))


def generate_aggregation(out):
    for sector in range(20):
        begin=16*sector
        text=["module","public import DistinctCycleLengths.V2C8CatalogueCover"]
        text.extend(f"import DistinctCycleLengths.V2C8CatalogueGroup{b:03d}" for b in range(begin,begin+16))
        text.extend(("", "namespace DistinctCycleLengths.V2C8Raw",
                     f"public theorem sector{sector:02d} : Sector {sector} := by",
                     "  intro i","  fin_cases i"))
        text.extend(f"  · exact group{b:03d}" for b in range(begin,begin+16))
        text.extend(("","end DistinctCycleLengths.V2C8Raw",""))
        (out/f"V2C8CatalogueSector{sector:02d}.lean").write_text("\n".join(text))
    text=["module","public import DistinctCycleLengths.V2C8CatalogueCover"]
    text.extend(f"import DistinctCycleLengths.V2C8CatalogueSector{j:02d}" for j in range(20))
    text.extend(("", "namespace DistinctCycleLengths.V2C8Raw",
                 "public theorem every_row (i : Fin 8000) : Witness (graphAt i.val) := by",
                 "  apply all_of_sectors _ i", "  intro s","  fin_cases s"))
    text.extend(f"  · exact sector{j:02d}" for j in range(20))
    text.extend(("", "end DistinctCycleLengths.V2C8Raw",""))
    (out/"V2C8AllRaw.lean").write_text("\n".join(text))


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--first-group",type=int,default=0)
    cli.add_argument("--last-group",type=int,default=320,help="exclusive group bound")
    cli.add_argument("--out", type=Path,default=OUT)
    cli.add_argument("--check-budgets",action="store_true")
    args=cli.parse_args()
    rs=catalogue_partition(HERE/"inputs/two-state-certificate.zip",HERE/"inputs/c8-explicit.json.gz")
    mesh=prepare(grid())
    if args.check_budgets:
        print("Minimum scalar surplus:",min((tickets(record,mesh,False)[1],pos,index)
              for pos,(index,record) in enumerate(rs)),"(units of 10^-10, position, archive index)")
    if not 0 <= args.first_group <= args.last_group <= 320:
        cli.error("invalid half-open group interval")
    args.out.mkdir(exist_ok=True,parents=True)
    if args.first_group == 0 and args.last_group == 320:
        generate_aggregation(args.out)
    for k in range(args.first_group,args.last_group):
        generate_group(args.out,k,rs,mesh)


if __name__=="__main__":
    main()
