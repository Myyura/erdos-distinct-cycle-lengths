module

public import DistinctCycleLengths.ExhaustionHeavySplit

/-! Failure of the prescribed matching mesh forces a positive amount of
rank into the high-rank portion of the first cutoff. The temporary packed
tight family is only used for this contradiction. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Finset MeasureTheory MetricFamily Mesh Mesh.Cutoff
open scoped Classical
noncomputable section

def firstAllowance (C M : ℝ) := (24*C+58)*M^((1:ℝ)/4)+1

structure Extraction (F : Family) (a γ budget : ℝ) where
  high : Family
  rest : Family
  highBlock : high.Blocks
  restBlock : rest.Blocks
  highCycles : ∀ i,(high.count i:ℝ) ≤ (1/a^2)*(high.blockRank i:ℝ)^2
  mass : γ < high.rank
  rank : high.rank+rest.rank≤F.rank
  cost : high.cost+rest.cost≤F.cost
  cap : high.cycles+rest.cycles≤F.cycles
  profit : F.profit-budget ≤ high.profit+rest.profit

theorem forced_extraction {C M δ c B γ a A₂ : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C)
    (ap : 0<a) (dp : 0<δ) {k K : ℕ} (Kp : 2≤K) (Kk : K≤k) (small : (K:ℝ)^2≤δ*(k:ℝ)^2)
    (price : ∀ u : ℝ,0≤u → u≤2*γ+4*a^2/δ → (24*C+58)*u^((1:ℝ)/4)/K ≤ 1/(k:ℝ))
    (T V packed : Family) (cap : T.cycles+V.cycles≤volume) (cost : V.cost≤M)
    (near : sharpCoefficient^2-1/k ≤ T.profit+V.profit)
    (ready : packed.Ready k δ c B) (sub : packed.cycles≤T.cycles) (pack : T.profit-(A₂+1)/k ≤ packed.profit)
    (bad : ¬RateMesh k (firstAllowance C M+A₂+6) δ c B) :
    Nonempty (Extraction V a γ (firstAllowance C M/k)) := by
  have kp : 2≤k := Kp.trans Kk
  have kn : 0<k := by omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kn
  have capV : V.cycles≤volume := (Measure.le_add_left le_rfl).trans cap
  obtain ⟨S,blocks,aff,count,direct,r,m,net⟩ := V.cut cn cuts capV kp (one_div_pos.mpr kr)
  have loss : V.profit-firstAllowance C M/k ≤ S.profit := by
    have u := Real.rpow_le_rpow V.cost_nonneg cost (by norm_num : (0:ℝ)≤1/4)
    have le := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u (by positivity : 0≤24*C+58)) kr.le
    dsimp [firstAllowance]; simp only [div_eq_mul_inv] at le net ⊢
    linarith only [le,net]
  obtain ⟨z,hb,rb,cond,low⟩ := heavy_split S blocks aff (direct.trans capV) kn Kp Kk count ap dp cn cuts small price (c:=c) (B:=B)
  refine ⟨⟨z.high,z.rest,hb,rb,cond,?_,z.rank.le.trans r,z.cost.le.trans m,z.cycles.le.trans direct,loss.trans_eq z.profit.symm⟩⟩
  by_contra! light
  obtain ⟨H,test,contained,cheap⟩ := low light
  let P := packed.join H
  obtain ⟨_,_,d,j⟩ := packed.join_bills H
  have full : P.cycles ≤ volume := d.le.trans ((add_le_add sub (contained.trans direct)).trans cap)
  apply bad (P.realize kn full (packed.join_ready H ready test) ?_)
  change P.profit = packed.profit+H.profit at j
  rw [j]
  simp only [div_eq_mul_inv] at near loss cheap pack ⊢
  linarith only [near,loss,cheap,pack]

end
end DistinctCycleLengths.Exhaustion
