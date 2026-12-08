module
public import DistinctCycleLengths.V2K14FixedFamily

/-! Keep the individual physical laws in the original 969-row ordering.
The two prescribed-spectrum rows occur at positions 207 and 751. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset MeasureTheory MetricFamily
noncomputable section

def sourceNumber : FixedIndex → Nat
  | .inl i => affineRows[i].sourceIndex
  | .inr (.inl i) => sphereRows[i].base.sourceIndex
  | .inr (.inr (.inl i)) => simplexRows[i].base.sourceIndex
  | .inr (.inr (.inr (.inl i))) => productRows[i].base.sourceIndex
  | .inr (.inr (.inr (.inr (.inl _)))) => 207
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 751
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => tiltedRow.base.sourceIndex

def sourceCycleMeasure (r : Fin 969) : Measure ℝ :=
  ∑ i : FixedIndex, if sourceNumber i % 969 = r.val then
    ∑ C ∈ Mesh.cycles (fixedFamily.graph i), (fixedFamily.law i).map (lengthOn C) else 0

theorem fixed_source_sum : fixedFamily.cycleMeasure = ∑ r : Fin 969,sourceCycleMeasure r := by
  unfold sourceCycleMeasure cycleMeasure
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let k : Fin 969 := ⟨sourceNumber i%969,Nat.mod_lt _ (by decide)⟩
  have eq (r : Fin 969) : (sourceNumber i%969=r.val) ↔ k=r := by change (k.val=r.val) ↔ k=r; exact Fin.ext_iff.symm
  simp_rw [eq]
  simp

end
end DistinctCycleLengths.V2K14Fixed
