module
public import DistinctCycleLengths.StationLargeRow

/-! The tree-size dichotomy puts every row on the common mesh and
subsequence supplied by the large-row threshold. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Filter MeasureTheory Mesh Exhaustion
open scoped Topology Classical

def LargePieceSplits : Prop := ∀ δ c B : ℝ,0<δ → δ≤1 → 0<c → 0<B →
  ∃ ε : ℝ,0<ε ∧ ∀ᶠ k : ℕ in atTop, ∀ V H : ℕ,k≤V → 2^H≤⌊δ*(k:ℝ)^2⌋₊ →
    ∀ {m n : ℕ} {G : Edges m n} (r : TreeRow G),V<r.stationCount → LargePiecesAt r V H k ε δ c B

theorem finite_split_of_rows (large : LargePieceSplits)
    (small : ∀ (d : Decorated) (i : Fin d.carrier.size) (k V H : ℕ) (ε δ c B : ℝ),
      0<δ → δ≤1 → (d.data.row i).atom.v≤V → RowSplitAt d V H k ε δ c B i) : FinitePacketSplit := by
  intro δ c B dp d1 cp bp
  obtain ⟨ε,ep,schedule⟩ := large δ c B dp d1 cp bp
  refine ⟨ε,ep,?_⟩
  filter_upwards [schedule] with k test
  intro V H kV _ qh d _
  apply split_of_rows
  intro i
  by_cases low : (d.data.row i).atom.v ≤ V
  · exact small d i k V H ε δ c B dp d1 low
  · cases shape : d.data.row i with
    | background b => simp [shape,Row.atom] at low
    | stations r =>
      have high : V<r.stationCount := by simpa [shape,Row.atom] using Nat.lt_of_not_ge low
      exact large_row_of_pieces d i r shape (test V H kV qh r high)

end DistinctCycleLengths.Stations
