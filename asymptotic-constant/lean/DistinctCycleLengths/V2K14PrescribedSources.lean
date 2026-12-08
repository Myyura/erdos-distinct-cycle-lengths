module
public import DistinctCycleLengths.V2K14PrescribedTrace
public import DistinctCycleLengths.V2K14PrescribedSourceTags

/-! Rows 207 and 751 in the full source-indexed fixed packing. The
unique source matches are checked across all 969 actual families. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
open MeasureTheory Finset V2K14Fixed MetricFamily
open scoped ENNReal
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private theorem select_tag {I : Type} [Fintype I] (tag : I → Nat) (row : I → Measure ℝ)
    (i : I) (r : Nat) (unique : ∀ k, tag k=r ↔ k=i) :
    (∑ k,if tag k=r then row k else 0) = row i := by
  classical
  calc
    _ = ∑ k,if k=i then row k else 0 := sum_congr rfl (fun k _ => if_congr (unique k) rfl rfl)
    _ = row i := by simp

private def slot {I : Type} (F : MetricFamily I) (i : I) : Measure ℝ :=
  ∑ C ∈ Mesh.cycles (F.graph i), (F.law i).map (lengthOn C)

private theorem slot_left {I J : Type} (F : MetricFamily I) (G : MetricFamily J) (i : I) :
    slot (F.join G) (.inl i) = slot F i := rfl

private theorem slot_right {I J : Type} (F : MetricFamily I) (G : MetricFamily J) (j : J) :
    slot (F.join G) (.inr j) = slot G j := rfl

private theorem slot_one {m n : Nat} (G : Mesh.Edges m n) (μ : Measure (Fin m → ℝ)) :
    slot (one G μ) () = ∑ C ∈ Mesh.cycles G, μ.map (lengthOn C) := rfl

private theorem source_at (i : FixedIndex) (r : Fin 969)
    (unique : ∀ k : FixedIndex, sourceNumber k % 969 = r.val ↔ k=i) :
    sourceCycleMeasure r = slot fixedFamily i :=
  select_tag (fun k : FixedIndex => sourceNumber k % 969)
    (slot fixedFamily) i r.val unique

theorem bipartite_source (cap : Nat→Nat) (checks : ∀ j<49051,rawOK Native.sweep cap j)
    (signs : ∀ i<Native.sweep.count,pieceOK Native.sweep i) :
    sourceCycleMeasure 207 ≤ Native.sweep.rowMeasure 207 49051 :=
  by
    have eq := source_at bipartiteIndex 207 (fun j => (source_tags j).1)
    simp only [bipartiteIndex,fixedFamily,merge,slot_right,slot_left,slot_one] at eq
    exact eq.le.trans (k33_original cap checks signs)

theorem tetra_source (cap : Nat→Nat) (checks : ∀ j<49051,rawOK Native.sweep cap j)
    (signs : ∀ i<Native.sweep.count,pieceOK Native.sweep i) :
    sourceCycleMeasure 751 ≤ Native.sweep.rowMeasure 751 49051 :=
  by
    have eq := source_at tetraIndex 751 (fun j => (source_tags j).2)
    simp only [tetraIndex,fixedFamily,merge,slot_right,slot_left,slot_one] at eq
    exact eq.le.trans (tetra_original cap checks signs)

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
