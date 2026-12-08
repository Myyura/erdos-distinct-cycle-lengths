module

public import DistinctCycleLengths.MetricCostCutoff
public import DistinctCycleLengths.ExhaustionSources
public import DistinctCycleLengths.EffectiveBounds

/-! The inverse-linear mesh error uses the cost-sensitive cutoff, near
optimal actual block families, and Poisson discretization. The structural
input is precisely the uniform balanced-cut rule. -/
@[expose] public section
namespace DistinctCycleLengths
open Mesh Mesh.Cutoff MeasureTheory Filter
open scoped Classical
noncomputable section
def UniformBlockCuts : Prop :=
  ∃ c : ℝ, 0≤c ∧ ∀ {m n : ℕ} (G : Mesh.Edges m n), Nonempty (BalancedRule G c)

theorem inverse_mesh_of_cuts (h : UniformBlockCuts) :
    ∃ E : ℝ, 0<E ∧ ∀ k : ℕ, 2 ≤ k → sharpCoefficient^2-E/k ≤ meshValue k := by
  obtain ⟨c,cn,cut⟩ := h
  let A := 8*c+58
  let E := 2*A+2
  have ap : 0<A := by dsimp [A]; linarith
  refine ⟨E,by dsimp [E]; positivity,?_⟩
  intro k hk
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  by_contra! bad
  let δ := (sharpCoefficient^2-E/k-meshValue k)/3
  have dp : 0<δ := div_pos (sub_pos.mpr bad) (by norm_num)
  obtain ⟨h,F,adm,cap,_,near,_,cost⟩ := near_optimal_blocks (sub_lt_self _ dp)
  let rule (i) : BalancedRule (F.graph i) c := (cut (F.graph i)).some
  obtain ⟨H,admH,dom,_,counts,_,_,gain⟩ := cost_sensitive_cutoff F adm cap rule cn hk dp
  have rounded := Poisson.mesh_rounding H (by omega : 0<k) admH (dom.trans cap)
    (fun i => BlockSplit.boundedBlocks_of_count _ (counts i))
  have bound : sharpCoefficient^2 ≤ 4 := by nlinarith only [pow_le_pow_left₀ coefficient_bounds.1 coefficient_bounds.2 2]
  have cnon : 0 ≤ F.integratedCost := Finset.sum_nonneg fun i _ => integral_nonneg_of_ae
    ((adm i).2.2.1.mono fun w hw => Finset.sum_nonneg (fun e _ => (hw e).le))
  have u : F.integratedCost ≤ (2:ℝ)^(4:ℝ) := by norm_num; linarith only [bound,cost]
  have z := Real.rpow_le_rpow cnon u (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_mul (by norm_num)] at z; norm_num at z
  have money := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z ap.le) kp.le
  change 2*F.integratedRank-F.integratedCost-A*F.integratedCost^((1:ℝ)/4)/k-δ ≤ _ at gain
  change sharpCoefficient^2-δ < _ at near
  dsimp [δ,E] at near gain bad
  simp only [div_eq_mul_inv] at near gain bad money rounded
  linarith only [near,gain,bad,money,rounded]

theorem eventually_inverse_mesh_of_cuts (h : UniformBlockCuts) :
    ∃ E : ℝ, 0≤E ∧ ∀ᶠ k : ℕ in atTop, sharpCoefficient^2-E/k ≤ meshValue k := by
  obtain ⟨E,ep,est⟩ := inverse_mesh_of_cuts h
  exact ⟨E,ep.le,(eventually_ge_atTop 2).mono fun k hk => est k hk⟩

theorem effective_of_cuts (h : UniformBlockCuts) : Paper.effectiveApproximation := by
  obtain ⟨E,ep,est⟩ := inverse_mesh_of_cuts h
  apply effective_of_bounds (explicit_upper_of_seed_bounds Cutoff.seed_mesh_bound)
  refine ⟨E,ep,(eventually_ge_atTop 2).mono ?_⟩
  intro k hk
  unfold Paper.meshGap
  linarith only [est k hk]

end
end DistinctCycleLengths
