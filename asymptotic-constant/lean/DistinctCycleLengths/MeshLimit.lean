module
public import DistinctCycleLengths.NumericalTheorem
public import DistinctCycleLengths.CutoffExponential

/-! Approximating the graph supremum by feasible metric families and the
mesh values. The qualitative convergence uses no cost-sensitive cutoff. -/
@[expose] public section
namespace DistinctCycleLengths
open Finset Filter MeasureTheory Mesh Mesh.Subdivision
open scoped Topology Classical

theorem near_optimal_seed {a : ℝ} (ha : a < sharpCoefficient^2) :
    ∃ n, ∃ H : SimpleGraph (Fin n), H.Connected ∧ DistinctLengths H ∧
      0 < edgeCount H ∧ 0 < rank H ∧ a < ((rank H:ℝ)^2/edgeCount H) ∧
        ((rank H:ℝ)^2/edgeCount H) ≤ sharpCoefficient^2 := by
  have cp : 0 < sharpCoefficient :=
    (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans_le sqrt_two_le_coefficient
  have root : Real.sqrt (max a 0) < sharpCoefficient :=
    (Real.sqrt_lt' cp).mpr (max_lt ha (sq_pos_of_pos cp))
  obtain ⟨s,hs,ls⟩ := exists_lt_of_lt_csSup ⟨0,zero_mem_seedRatios⟩ root
  have upper := le_csSup seeds_bddAbove hs
  obtain ⟨n,H,hc,hd,hm,eq⟩ := hs
  have sp := (Real.sqrt_nonneg _).trans_lt ls
  have rp : 0 < rank H := by
    by_contra! hz
    rw [eq,show rank H=0 by omega,Nat.cast_zero,zero_div] at sp
    exact lt_irrefl _ sp
  have sq : s^2=(rank H:ℝ)^2/edgeCount H := by rw [eq,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨n,H,hc,hd,hm,rp,?_,?_⟩
  · rw [← sq]
    exact (le_max_left _ _).trans_lt ((Real.sqrt_lt' sp).mp ls)
  · rw [← sq]; exact pow_le_pow_left₀ sp.le upper _

theorem near_optimal_family {a : ℝ} (ha : a < sharpCoefficient^2) :
    ∃ F : MetricFamily (Fin 1), F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      a < F.integratedRank ∧ F.integratedRank ≤ sharpCoefficient^2 ∧ F.integratedCost = F.integratedRank := by
  obtain ⟨n,H,hc,hd,hm,hr,lo,up⟩ := near_optimal_seed ha
  obtain ⟨F,good,cap,r,c⟩ := Cutoff.initial_family (labelsOf H) (labels_connected hc) (labels_distinct hd) hr hm
  exact ⟨F,good,cap,r ▸ lo,r ▸ up,c.trans r.symm⟩

/-- The finite LP values actually converge to the squared sharp constant. -/
theorem mesh_tendsto_sharp : Tendsto meshValue atTop (𝓝 (sharpCoefficient^2)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun a hi => (eventually_gt_atTop 0).mono (fun _ hk => (meshValue_le_sharp hk).trans_lt hi)⟩
  intro a ha
  obtain ⟨F,h,cap,lo,_,eq⟩ := near_optimal_family ha
  have small : Tendsto (fun k : ℕ => (2:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [Poisson.eventually_mesh_rounding F h cap,small.eventually_lt_const (sub_pos.mpr lo)]
    with k hk he
  rw [eq] at hk
  linarith only [he,hk]

end DistinctCycleLengths
