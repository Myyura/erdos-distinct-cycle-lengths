module
public import DistinctCycleLengths.ExplicitMesh
public import DistinctCycleLengths.MetricFamilyOperations

/-! Finite metric-block sources for the initial exhaustion invariant,
with a common integrated-rank bound and a common integrated-cost bound. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter MeasureTheory Mesh MetricFamily
open scoped Classical Topology

theorem near_optimal_blocks {a : ℝ} (ha : a < sharpCoefficient^2) :
    ∃ h, ∃ F : MetricFamily (Fin h), F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      (∀ i, isCyclicBlock (F.graph i) = true) ∧
      a < 2*F.integratedRank-F.integratedCost ∧
      F.integratedRank ≤ 2*sharpCoefficient^2 ∧ F.integratedCost ≤ 4*sharpCoefficient^2 := by
  have cp : 0<sharpCoefficient := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans_le sqrt_two_le_coefficient
  obtain ⟨n,H,conn,dist,hm,rp,near,_⟩ := near_optimal_seed (max_lt ha (sq_pos_of_pos cp))
  let γ := (rank H:ℝ)^2/edgeCount H
  change max a 0 < γ at near
  have smallLog : Tendsto (fun k : ℕ => Real.log k/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero]
      using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have smallC : Tendsto (fun k : ℕ => (2*γ+4)/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have small : Tendsto (fun k : ℕ => (2*γ+8*Real.log k+4)/k) atTop (𝓝 0) := by
    convert smallC.add (smallLog.const_mul 8) using 2
    · ring
    · ring
  obtain ⟨k,hk,err⟩ := ((eventually_ge_atTop 4).and (small.eventually_lt_const (sub_pos.mpr near))).exists
  obtain ⟨F,adm,cap,blocks,_,gain⟩ := Cutoff.grid_cut_blocks conn dist rp hk
  change γ-_ ≤ _ at gain
  have low : max a 0 < 2*F.integratedRank-F.integratedCost := by linarith only [err,gain]
  have budgets := nonnegative_profit_budgets F adm cap ((le_max_right _ _).trans low.le)
  let e := (Fintype.equivFin (Cutoff.Small (Subdivision.labelsOf H) k)).symm
  refine ⟨_,F.reindex e,fun i => adm (e i),(F.reindex_cycles e).trans_le cap,fun i => blocks (e i),?_⟩
  rw [reindex_rank,reindex_cost]
  exact ⟨(le_max_left _ _).trans_lt low,budgets⟩

structure BlockSource where
  count : ℕ
  model : MetricFamily (Fin count)
  admissible : model.Admissible
  capacity : model.cycleMeasure ≤ volume
  blocks : ∀ i, isCyclicBlock (model.graph i) = true

theorem exhaustion_initial_sources :
    ∃ src : ℕ → BlockSource,
      (∀ t, (src t).model.integratedRank ≤ 2*sharpCoefficient^2 ∧
            (src t).model.integratedCost ≤ 4*sharpCoefficient^2) ∧
      (∀ a < sharpCoefficient^2, ∀ᶠ t : ℕ in atTop,
        a < 2*(src t).model.integratedRank-(src t).model.integratedCost) := by
  have rows (t : ℕ) := near_optimal_blocks (a := sharpCoefficient^2-1/((t:ℝ)+1))
    (sub_lt_self _ (by positivity))
  choose m f adm cap blocks close budgets using rows
  let src (t) : BlockSource := ⟨m t,f t,adm t,cap t,blocks t⟩
  refine ⟨src,budgets,?_⟩
  intro a ha
  have small : Tendsto (fun t : ℕ => 1/((t:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [small.eventually_lt_const (sub_pos.mpr ha)] with t h
  change a < 2*(f t).integratedRank-(f t).integratedCost
  linarith only [close t,h]

end DistinctCycleLengths
