module
public import DistinctCycleLengths.CurrentResidualDensity
public import DistinctCycleLengths.CurrentNumericalConsequences
public import DistinctCycleLengths.TreeUpperBound
public import DistinctCycleLengths.V2FiveGraph
public import DistinctCycleLengths.V2C8BipartiteReduction

/-! Intervals for the sharp coefficient in the revised manuscript.
The five-graph and spanning-tree interval has no certificate hypotheses.
The full-precision Section 7 statement exposes the graph comparisons
still needed after all residual integrals have been evaluated. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentPaper
open Filter MeasureTheory RigidApex SimpleGraph V2.TwoState.Hull

theorem five_graph_tree_interval :
    1.56528802922891655 < sharpCoefficient ∧ sharpCoefficient < 1.650072532254909 := by
  have pos := coefficient_pos
  have lower := V2FiveGraph.coefficient_lower_bound
  have upper := SpanningTree.sharpCoefficient_tree_upper.1
  constructor
  · by_contra! h
    have small := sq_le_sq' (by linarith : -(1.56528802922891655:ℝ) ≤ sharpCoefficient) h
    norm_num at small lower
    linarith
  · apply upper.trans_lt
    apply (Real.sqrt_lt' (by norm_num)).mpr
    exact TreeBound.treeIntegralConstant_lt.trans (by norm_num)

theorem section_seven_interval
    (cover : V2K14.physical.cycleMeasure ≤ volume.withDensity CurrentResidual.occupiedEnvelope)
    (tables : ∀ j : Fin 8000, ¬verifiedDiagonal j → (Kernels.diagonalDiagram j).hasDiagonalTable)
    (outside : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      VertexConnectivity H 3 → V2.ThreeCut.NoThreeCut H →
      (∀ i, ¬(explicitKernel i).represents (ends H)) →
      (∀ j, ¬(Kernels.diagonalDiagram j).represents (ends H)) →
      ¬wheelOrClique (ends H) → ¬largeBiclique (ends H) →
      (numberedKernel (ends H)).hasEntropyWeights) :
    (V2K14.Ledger.target:ℝ) ≤ sharpCoefficient^2 ∧
    1.575237708669818346654938 < sharpCoefficient ∧ sharpCoefficient < 1.57659245849 ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) + 1.5752 * Real.sqrt n < extremalEdges n) ∧
    (∀ n : ℕ, 1 ≤ n → (extremalEdges n : ℝ) < n + 1.5766 * Real.sqrt n) := by
  obtain ⟨sq,lo⟩ := CurrentResidual.proposition_7_1_of_occupied_envelope cover
  obtain ⟨hi,_⟩ := coefficient_bound_of_remaining_nonbiclique_weights tables outside
  exact ⟨sq,lo,hi,numerical_prescribed_order lo hi⟩
end DistinctCycleLengths.CurrentPaper
