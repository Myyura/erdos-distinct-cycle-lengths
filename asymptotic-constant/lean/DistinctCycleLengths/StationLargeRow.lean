module
public import DistinctCycleLengths.StationPiecePartition
public import DistinctCycleLengths.StationRowAssembly

/-! Passage from the actual packet edge partition of a large tree row
to its contribution to the ordinary and exceptional Borel families. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Cutoff Exhaustion
open scoped Classical Topology

def rowLoss (a : AtomRow) (V k : ℕ) (ε : ℝ) :=
  (6/(k:ℝ))*(a.clipped V k:ℝ)+2*(a.high V ⌊ε*k⌋₊:ℝ)

def LargePiecesAt {m n : ℕ} {G : Edges m n} (r : TreeRow G) (V H k : ℕ) (ε δ c B : ℝ) : Prop :=
  ∃ good pending : Finset (Mesh.Cutoff.Piece G), Disjoint good pending ∧ Separate G (good∪pending) ∧
    (∀ p∈good,PieceReady G k δ c B p) ∧
    (∑ p∈pending,pieceRank G p)≤(Row.stations r).rankTail H ∧
    2*((m+1-n:ℕ):ℝ)-rowLoss (Row.stations r).atom V k ε ≤ 2*(∑ p∈good∪pending,(pieceRank G p:ℝ))

theorem large_row_of_pieces (d : Decorated) (i : Fin d.carrier.size) {V H k : ℕ} {ε δ c B : ℝ}
    (r : TreeRow (d.carrier.model.graph i)) (shape : d.data.row i = .stations r)
    (parts : LargePiecesAt r V H k ε δ c B) : RowSplitAt d V H k ε δ c B i := by
  obtain ⟨good,pending,dis,sep,ready,rank,deficit⟩ := parts
  let G := d.carrier.model.graph i
  let μ := d.carrier.model.law i
  let := (d.carrier.adm i).1
  have fee : 0≤rowLoss (Row.stations r).atom V k ε := by unfold rowLoss; positivity
  obtain ⟨O,U,test,capacity,profit,cost,_⟩ := families_of_piece_partition G μ
    (d.carrier.adm i).2.2.1 (d.carrier.adm i).2.2.2 good pending dis sep ready fee deficit
  refine ⟨O,U,test,capacity,?_,?_⟩
  · rw [shape]
    apply le_trans _ profit
    unfold rowLoss; dsimp only [Family.blockRank,μ]
    ring_nf; rfl
  · rw [shape]
    have rr : (∑ p∈pending,(pieceRank G p:ℝ)) ≤ ((Row.stations r).rankTail H:ℝ) := by exact_mod_cast rank
    have scaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rr (by norm_num : (0:ℝ)≤2)) (measureReal_nonneg (μ:=μ) (s:=Set.univ))
    have hc := cost.trans scaled
    have rankNonneg : 0≤((Row.stations r).rankTail H:ℝ)*μ.real Set.univ := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    have stripNonneg : 0≤((Row.stations r).atom.strip V ⌊δ*(k:ℝ)^2⌋₊:ℝ)*μ.real Set.univ := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    change U.cost ≤ 0+2*(_*μ.real Set.univ)+4*(_*μ.real Set.univ)
    linarith only [hc,rankNonneg,stripNonneg]

end DistinctCycleLengths.Stations
