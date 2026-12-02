module

public import DistinctCycleLengths.CyclePencil
public import DistinctCycleLengths.PolynomialFactors
public import DistinctCycleLengths.TreeTransfer

/-! # The upper bound in Theorem 1.4 -/

public section
namespace DistinctCycleLengths.SpanningTree
open SimpleGraph Finset TreeBound
open scoped Classical

theorem cycleTransferLaw : CycleTransferLaw := by
  intro n G hG c hc
  obtain ⟨root⟩ := hG.nonempty
  obtain ⟨w,hw,hpg⟩ := spanningTreeGeneratingFactors G root hG c
  apply compressedCoefficients (trees G) (fun T => (c ∩ T).card) (c.card-1) _
    (trees G).card _ w hw hpg
  · intro T hT
    obtain ⟨e,he,hn⟩ := not_subset.mp (no_tree_cycle G hT hc)
    have hmissing := card_pos.mpr (show (c \ T).Nonempty from ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩)
    have htotal := card_inter_add_card_sdiff c T
    omega
  · exact_mod_cast (trees_nonempty G hG).card_pos

/-- The cycle-price inequality on uniformly weighted admissible connected simple graphs. -/
theorem uniformTreePrice : UniformTreePrice := uniformTreePrice_of_transfer cycleTransferLaw

/-- The upper half of Theorem 1.4 and the paper's explicit decimal bound. -/
theorem sharpCoefficient_tree_upper :
    sharpCoefficient ≤ Real.sqrt treeIntegralConstant ∧
    Real.sqrt treeIntegralConstant < 16501/10000 ∧
    Real.sqrt treeIntegralConstant < Real.sqrt 3 := by
  have hb := treeIntegralConstant_lt
  have hd : (4095/1504 : ℝ) < (16501/10000)^2 := by norm_num
  refine ⟨sharpCoefficient_le_of_transfer cycleTransferLaw, ?_, ?_⟩
  · exact (Real.sqrt_lt' (by norm_num)).mpr (hb.trans hd)
  · have hI : 0 ≤ treeIntegralConstant := by
      rw [← treePrice_integral]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun t _ => treePrice_nonneg t)
    exact Real.sqrt_lt_sqrt hI (by linarith)

end DistinctCycleLengths.SpanningTree
