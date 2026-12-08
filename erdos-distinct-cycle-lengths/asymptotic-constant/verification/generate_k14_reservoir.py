"""Build Lean checks tying moving affine rows to the ledger and the short reservoir."""
import argparse
import re

from generate_k14_fixed_affine import HERE


def files(medium):
    tag = "Mid" if medium else ""
    namespace = "MidSpectra" if medium else "Spectra"
    predicate = "(fun p => (p.1.valid && roleMatches p) && clearsReservoir p)"
    shards = []
    for index in range(25):
        source = f"V2K14{tag}RowSpectra{index:02}"
        part_names = re.findall(r"^def (part\d+) :", (HERE / f"{source}.lean").read_text(), re.M)
        module = f"V2K14{tag}Reservoir{index:02}"
        shards.append((source, module))
        lines = ["module", f"public import DistinctCycleLengths.{source}",
                 "public import DistinctCycleLengths.V2K14ReservoirBands", "",
                 "@[expose] public section", f"namespace DistinctCycleLengths.V2K14Moving.{namespace}.{source}",
                 "open V2K14.Ledger", "set_option maxRecDepth 16000",
                 "set_option maxHeartbeats 5000000", ""]
        for part in part_names:
            lines += [f"private theorem {part}Ledger : {part}.all {predicate} := by decide +kernel"]
        lines += [f"theorem ledger : bindings.all {predicate} := by",
                  "  simp [bindings" + "".join("," + part + "Ledger" for part in part_names) + "]",
                  "", f"end DistinctCycleLengths.V2K14Moving.{namespace}.{source}", ""]
        yield module, "\n".join(lines)
    name = f"V2K14Moving{tag}Reservoir"
    lines = ["module", f"public import DistinctCycleLengths.V2K14Moving{tag}Spectra"]
    lines += [f"public import DistinctCycleLengths.{module}" for _, module in shards]
    lines += ["", "/-! Ledger cycle counts and zero short-reservoir load on every selected source row. -/",
              "@[expose] public section", f"namespace DistinctCycleLengths.V2K14Moving.{namespace}",
              "open V2K14.Ledger V2MaskGraph V2K14Fixed MetricFamily MeasureTheory Finset", "",
              f"theorem reservoir_checks : bindings.all {predicate} := by",
              "  simp [bindings," + ",".join(source + ".ledger" for source, _ in shards) + "]", "",
              "theorem physical_ledger (p : AffineRow × Spectrum.Verified) (hp : p ∈ bindings) :",
              "    ((V2K14.Ledger.rows[p.1.sourceIndex]?).map Totals.roles = some (Mesh.cycles p.1.graph).card) ∧",
              "    (∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 := by",
              "  have raw := List.all_eq_true.mp reservoir_checks p hp",
              "  simp only [Bool.and_eq_true] at raw",
              "  have same := List.all_eq_true.mp aligned p hp",
              "  exact ⟨actual_roles same raw.1.2, no_reservoir_mass raw.1.1 same raw.2⟩",
              "", f"end DistinctCycleLengths.V2K14Moving.{namespace}", ""]
    yield name, "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--medium", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, body in files(args.medium):
        path = HERE / f"{name}.lean"
        if args.check:
            if path.read_text() != body:
                raise ValueError(f"generated module differs: {path}")
        else:
            path.write_text(body)


if __name__ == "__main__":
    main()
