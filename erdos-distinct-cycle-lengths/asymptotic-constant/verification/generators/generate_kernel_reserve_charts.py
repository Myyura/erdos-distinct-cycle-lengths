"""Generate fundamental-cycle charts and Lean reserve proofs for the C8 catalogue."""
import argparse
import json
import gzip
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_catalogue_reserves import chord_indices, j_source
from generate_c8_diagrams import HERE, catalogue_partition, low_rank_rows, encode
from generate_c8_kernels import walk


def chart(edges):
    n = 1 + max(map(max, edges))
    m = len(edges)
    chords = chord_indices(edges, n)
    forest = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        if e not in chords:
            forest[u].append((v, e))
            forest[v].append((u, e))
    paths = [None] * n
    paths[0] = 0
    queue = [0]
    for v in queue:
        for u, e in forest[v]:
            if paths[u] is None:
                paths[u] = paths[v] | (1 << e)
                queue.append(u)
    cuts = [sum(1 << v for v in range(n) if paths[v] & (1 << e)) for e in range(m)]
    words = [(1 << e) ^ paths[edges[e][0]] ^ paths[edges[e][1]] for e in chords]
    return chords, cuts, words


def lean_list(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def chart_code(edges):
    return "⟨" + ",".join(lean_list(values) for values in chart(edges)) + "⟩"


def write_group(out, group, records, limit=25):
    name = f"V2KernelReserveGroup{group:03d}"
    lines = [
        "module",
        f"import all DistinctCycleLengths.V2C8CatalogueGroup{group:03d}",
        "public import DistinctCycleLengths.V2KernelReserveArithmetic",
        "public import DistinctCycleLengths.V2C8CatalogueIndex",
        "",
        "/-! Spanning-tree charts and full-character reserve for the fixed physical records. -/",
        "public section",
        "namespace DistinctCycleLengths.V2C8Raw",
        "open V2.TwoState.Hull.ReserveRows",
        "set_option maxRecDepth 64000",
        "set_option maxHeartbeats 16000000",
        "",
    ]
    certificates = []
    for index, (edges, den, _) in records[25*group:25*group+limit]:
        packed = int(encode(index, edges)[::-1], 16)
        lines.extend([
            f"private theorem reserve{index} : SourceWitness {packed} := by",
            f"  exact ⟨{den},cells{index},",
            f"    {chart_code(edges)},paid{index}._proof_1_1,by decide +kernel⟩",
            "",
        ])
        certificates.append(f"reserve{index}")
    if len(certificates) == 25:
        lines.extend([
            f"theorem reserves{group:03d} (i : Fin 25) :",
            f"    SourceWitness (graphAt (25*{group}+i.val)) := by",
            "  fin_cases i",
            *[f"  · exact {cert}" for cert in certificates],
            "",
        ])
    lines.append("end DistinctCycleLengths.V2C8Raw")
    (out / f"{name}.lean").write_text("\n".join(lines)+"\n")


def write_explicit(out, index, record):
    edges, den, rows = record
    m, n = len(edges), max(map(max, edges))+1
    name = f"V2KernelReserveExplicit{index:04d}"
    base_name = f"V2KernelGraph{index:04d}"
    if not (HERE.parent/"lean/DistinctCycleLengths"/(base_name+".lean")).exists():
        base_name = f"V2PaidKernel{index:04d}"
    assert index<16**4 and n<=16 and m<32
    digits = f"{index:04x}{n-1:x}{m:02x}" + "".join(f"{u:x}{v:x}" for u,v in edges)
    packed = int(digits[::-1], 16)
    rows = [(mask, num) for mask, num in sorted(rows) if num]
    codes = []
    for mask, _ in rows:
        _, start, steps = walk(edges, mask)
        vertex = start
        code = (len(steps)-1) << 107
        assert 1 <= len(steps) <= 16
        for j, (edge, following) in enumerate(steps):
            assert 0<=edge<32 and 0<=vertex<16
            code |= (edge + (vertex<<5)) << (111+9*j)
            vertex = following
        assert vertex==start
        codes.append(code)
    namespace = "DistinctCycleLengths.V2.TwoState.Hull.ReserveRows"
    base = name+"Base"
    space = namespace+f".Wide{index}"
    def module(depends, body, ns=space):
        return "\n".join(["module", *[f"public import DistinctCycleLengths.{dep}" for dep in depends], "",
                           "@[expose] public section", "namespace "+ns, "set_option maxRecDepth 64000",
                           "set_option maxHeartbeats 24000000", "",*body,"","end "+ns,""])
    defs = ["def rows : List (Nat × Nat) := ["+",".join(f"({m},{x})" for m,x in rows)+"]",
            "def walks : List Nat := "+lean_list(codes),
            f"def chart : Chart := {chart_code(edges)}"]
    (out/(base+".lean")).write_text(module(["V2KernelReserveArithmetic"], defs))
    facts = [("Walk", f"(rows.zip walks).all (fun p => simpleWide {packed} p.2 p.1.1)"),
             ("Order", "decide (rows.map Prod.fst).Nodup"),
             ("Unit", f"(List.range {m}).all (fun e => (rows.map (fun p => if p.1.testBit e then p.2 else 0)).sum=={den})"),
             ("Topology", f"topologyCheck (packedEndpoints {packed}) chart"),
             ("Mass", f"rows.all (fun p => ReserveArithmetic.massOK {den} p.2)"),
             ("Walsh", f"Walsh.good (chart.indices {m}) {den} rows"),
             ("Score", f"ReserveArithmetic.scoreOK {m} {n} {den} rows")]
    fact_lines = [f"theorem ok{tag} : {expr}=true := by decide +kernel" for tag,expr in facts]
    deps = [base]
    if index==8032:
        for (tag,_), line in zip(facts,fact_lines):
            part = name+tag
            (out/(part+".lean")).write_text(module([base], [line]))
            deps.append(part)
        fact_lines=[]
    body=[*fact_lines,"",f"theorem support : supportCheck {packed} {den} rows walks=true := by",
          "  simp only [supportCheck,Bool.and_eq_true]",
          "  exact ⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,okWalk⟩,okOrder⟩,okUnit⟩", "",
          f"theorem source : sourceCheck (packedEndpoints {packed}) chart {den} rows=true := by",
          "  simp only [sourceCheck,Bool.and_eq_true]",
          "  exact ⟨⟨⟨okTopology,okMass⟩,okWalsh⟩,okScore⟩","","end "+space,
          "namespace "+namespace,
          f"theorem wide{index} : ∃ d rs codes a, supportCheck {packed} d rs codes=true ∧",
          f"    sourceCheck (packedEndpoints {packed}) a d rs=true :=",
          f"  ⟨{den},Wide{index}.rows,Wide{index}.walks,Wide{index}.chart,Wide{index}.support,Wide{index}.source⟩"]
    source=module(deps,body)
    source=source[:source.rfind("end "+space)]+"end "+namespace+"\n"
    (out / f"{name}Data.lean").write_text(source)
    lines = ["module","public import DistinctCycleLengths.V2KernelExplicitReserve",
             f"public import DistinctCycleLengths.{base_name}",f"import DistinctCycleLengths.{name}Data","",
             "namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels","open ReserveRows","",
             f"public theorem reserveExplicit{index} : HasReserve g{index} 0 := by",
             f"  obtain ⟨d,rs,codes,a,support,check⟩ := wide{index}",
             f"  have graph : (kernelFromPacked {packed}).graph=g{index} := by",
             f"    funext e;change Fin {m} at e;fin_cases e <;> rfl",
             f"  rw [←graph]", "  exact explicit_integer_reserve _ d rs codes a support check","",
             "end DistinctCycleLengths.V2.TwoState.Hull.Kernels"]
    (out / f"{name}.lean").write_text("\n".join(lines)+"\n")


def write_cover(out, explicit_indices):
    directory = HERE.parent/"lean/DistinctCycleLengths"
    for sector in range(20):
        name = f"V2KernelReserveSector{sector:02d}"
        body = (directory/f"V2C8CatalogueSector{sector:02d}.lean").read_text()
        body = body.replace("V2C8CatalogueCover", "V2KernelReserveCoverage")
        body = body.replace("V2C8CatalogueGroup", "V2KernelReserveGroup")
        body = body.replace("theorem sector", "theorem reserveSector").replace(": Sector ", ": ReserveSector ")
        body = body.replace("exact group", "exact reserves")
        target = "V2.TwoState.Hull"
        actual = (f"public theorem physicalReserveSector{sector:02d} (i : Fin 400) :\n"
                  f"    {target}.HasReserve ({target}.Kernels.diagonalDiagram "
                  f"⟨400*{sector}+i.val,by omega⟩).graph 0 :=\n"
                  f"  sector_reserve {sector} reserveSector{sector:02d} i\n\n")
        body = body.replace("end DistinctCycleLengths.V2C8Raw",actual+"end DistinctCycleLengths.V2C8Raw")
        (out/(name+".lean")).write_text(body)
    body = (directory/"V2C8AllRaw.lean").read_text()
    body = body.replace("V2C8CatalogueCover","V2KernelReserveCoverage")
    body = body.replace("V2C8CatalogueSector","V2KernelReserveSector")
    body = body.replace("theorem every_row (i : Fin 8000) : Witness (graphAt i.val)",
                        "theorem every_reserve (i : Fin 8000) : V2.TwoState.Hull.HasReserve (V2.TwoState.Hull.Kernels.diagonalDiagram i).graph 0")
    body = body.replace("apply all_of_sectors", "apply all_reserves_of_sectors")
    body = body.replace("exact sector", "exact reserveSector")
    (out/"V2KernelEveryReserve.lean").write_text(body)
    lines = ["module","public import DistinctCycleLengths.V2KernelReserveCoverage",
             "import DistinctCycleLengths.V2KernelEveryReserve",
             "import DistinctCycleLengths.V2KernelWheelReserve",
             *[f"import DistinctCycleLengths.V2KernelReserveExplicit{i:04d}" for i in explicit_indices if i<8033],
             "", "namespace DistinctCycleLengths.V2.TwoState.Hull",
             "open Kernels", "", "public theorem catalogue_reserves : CatalogueBaseline := by",
             "  refine ⟨?_,V2C8Raw.every_reserve⟩","  intro i","  fin_cases i",
             *[f"  · exact reserveExplicit{i}" for i in explicit_indices if i<8033],
             "  · exact Wheel.exceptional_wheel_reserves.1","  · exact Wheel.exceptional_wheel_reserves.2.1",
             "  · exact Wheel.exceptional_wheel_reserves.2.2","",
             "end DistinctCycleLengths.V2.TwoState.Hull"]
    (out/"V2KernelCatalogueBaseline.lean").write_text("\n".join(lines)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE.parent/"lean/DistinctCycleLengths")
    parser.add_argument("--first-group", type=int, default=0)
    parser.add_argument("--last-group", type=int, default=319)
    parser.add_argument("--explicit", action="store_true", help="generate the 33 non-wheel explicit sources instead")
    parser.add_argument("--cover", action="store_true", help="generate the finite assembly")
    args = parser.parse_args()
    if args.cover:
        data = json.loads(gzip.decompress((HERE/"inputs/c8-explicit.json.gz").read_bytes()))
        write_cover(args.output,[r[0] for r in data["records"]])
        return
    if args.explicit:
        records = low_rank_rows(HERE/"inputs/two-state-certificate.zip")
        data = json.loads(gzip.decompress((HERE/"inputs/c8-explicit.json.gz").read_bytes()))
        for index, edges, masks, *_ in data["records"]:
            if index < len(records):
                write_explicit(args.output, index, records[index])
            elif index == 8032:
                write_explicit(args.output, index, j_source(HERE/"inputs/two-state-certificate.zip",edges,masks))
        return
    if not 0 <= args.first_group <= args.last_group < 320:
        parser.error("group range must lie between 0 and 319")
    records = catalogue_partition(HERE/"inputs/two-state-certificate.zip", HERE/"inputs/c8-explicit.json.gz")
    for group in range(args.first_group, args.last_group + 1):
        write_group(args.output, group, records)


if __name__ == "__main__":
    main()
