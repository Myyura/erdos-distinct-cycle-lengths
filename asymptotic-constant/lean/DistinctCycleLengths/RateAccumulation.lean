module
public import DistinctCycleLengths.RateProcessMoments

/-! Summing the mixed pair charges against the initial exponential overlap.
The normalized expected mass deteriorates only linearly in the round number. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound.Process
open Finset
open scoped Classical
noncomputable section
variable {E V J : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (P : Process E V J)

def Overlap (j : J) (c ζ : ℝ) : Prop :=
  ∀ e, (∑ f ∈ univ.filter (fun f => overlaps (P.edge e) (P.edge f)),
    P.initial j f*Real.exp (c*((P.edge e∩P.edge f).card:ℝ))) ≤ ζ

omit [DecidableEq E] [Fintype V] in
theorem factor_bound {D : ℝ} (H : P.Valid D) (i : ℕ) (e f : E) (c K : ℝ)
    (time : P.h*i ≤ c) (growth : Real.exp ((P.h*i)*(2*D^2*P.u)) ≤ K) :
    P.pairFactor D e f^i ≤ Real.exp (-P.h)^i*K*Real.exp (c*((P.edge e∩P.edge f).card:ℝ)) := by
  let l : ℝ := (P.edge e∩P.edge f).card
  have l0 : 0 ≤ l := Nat.cast_nonneg _
  have a0 : 0 ≤ P.h*(i:ℝ) := mul_nonneg H.positiveStep (Nat.cast_nonneg _)
  rw [pairFactor,← Real.exp_nat_mul,← Real.exp_nat_mul]
  calc
    _ ≤ Real.exp ((i:ℝ)*(-P.h))*Real.exp ((P.h*i)*(2*D^2*P.u))*Real.exp (c*l) := by
      rw [← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change (i:ℝ)*(P.h*(l-2+2*D^2*P.u)) ≤ _
      nlinarith only [a0,mul_le_mul_of_nonneg_right time l0]
    _ ≤ _ := by gcongr

omit [DecidableEq E] [Fintype V] in
theorem pair_charge_bound {D : ℝ} (H : P.Valid D) (i : ℕ) (j : J) (e : E) (c K ζ : ℝ)
    (time : P.h*i ≤ c) (growth : Real.exp ((P.h*i)*(2*D^2*P.u)) ≤ K)
    (overlap : P.Overlap j c ζ) :
    (∑ f ∈ univ.filter (fun f => overlaps (P.edge e) (P.edge f)),
      P.pairFactor D e f^i*(P.initial j e*P.initial j f)) ≤ Real.exp (-P.h)^i*P.initial j e*(K*ζ) := by
  let N := univ.filter (fun f => overlaps (P.edge e) (P.edge f))
  have K0 : 0 ≤ K := (Real.exp_nonneg _).trans growth
  calc
    _ ≤ ∑ f ∈ N, (Real.exp (-P.h)^i*P.initial j e*K)*
        (P.initial j f*Real.exp (c*((P.edge e∩P.edge f).card:ℝ))) := by
      apply sum_le_sum; intro f _
      apply (mul_le_mul_of_nonneg_right (P.factor_bound H i e f c K time growth)
        (mul_nonneg (H.initial_nonneg j e) (H.initial_nonneg j f))).trans_eq; ring
    _ = (Real.exp (-P.h)^i*P.initial j e*K)*(∑ f ∈ N, P.initial j f*Real.exp (c*((P.edge e∩P.edge f).card:ℝ))) := by rw [mul_sum]
    _ ≤ (Real.exp (-P.h)^i*P.initial j e*K)*ζ := by
      exact mul_le_mul_of_nonneg_left (overlap e) (mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (H.initial_nonneg j e)) K0)
    _ = _ := by ring

theorem expected_lower {D δ : ℝ} (H : P.Valid D) (C : P.Constants D δ) (δ0 : 0 ≤ δ)
    (i : ℕ) (j : J) (e : E) (c K ζ : ℝ) (ζ0 : 0 ≤ ζ)
    (time : P.h*i ≤ c) (growth : Real.exp ((P.h*i)*(2*D^2*P.u)) ≤ K)
    (overlap : P.Overlap j c ζ) :
    Real.exp (-P.h)^i * P.initial j e * (1-(i:ℝ)*(δ+P.η+K*ζ/P.u)) ≤ P.expected i j e := by
  let p := Real.exp (-P.h)
  let γ := (1-δ)/(1+P.η)
  let cost := K*ζ/P.u
  let s := δ+P.η+cost
  have pp : 0 ≤ p := Real.exp_nonneg _
  have hK := (Real.exp_nonneg _).trans growth
  have he := H.initial_nonneg j e
  have hu := H.pairTolerance
  have hη := H.repairTolerance
  have hden : 0 < 1+P.η := by linarith
  have γ0 : 0 ≤ γ := div_nonneg (sub_nonneg.mpr C.delta_le_one) hden.le
  have γ1 : γ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have γlo : 1-(δ+P.η) ≤ γ := (le_div_iff₀ hden).mpr (by nlinarith [mul_nonneg δ0 hη,sq_nonneg P.η])
  have cost0 : 0 ≤ cost := div_nonneg (mul_nonneg hK ζ0) hu.le
  have s0 : 0 ≤ s := by dsimp [s]; linarith
  change p^i*P.initial j e*(1-(i:ℝ)*s) ≤ _
  induction i with
  | zero => simp [expected,RateHistory.mean,state]
  | succ i ih =>
    have hmono : P.h*(i:ℝ) ≤ P.h*((i+1:ℕ):ℝ) := by push_cast; linarith [H.positiveStep]
    have g0 : 0 ≤ 2*D^2*P.u := by positivity
    have gprev := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmono g0)).trans growth
    have prev := ih (hmono.trans time) gprev
    have charge := P.pair_charge_bound H (i+1) j e c K ζ time growth overlap
    have step := P.expected_step H C i j e
    have bound := step.trans (add_le_add_right (mul_le_mul_of_nonneg_left charge (inv_nonneg.mpr hu.le)) _)
    have form : p*γ = Real.exp (-P.h)*(1-δ)/(1+P.η) := by dsimp [p,γ]; ring
    rw [← form] at bound
    have z := mul_le_mul_of_nonneg_left prev (mul_nonneg pp γ0)
    have num : 1-((i+1:ℕ):ℝ)*s ≤ γ*(1-(i:ℝ)*s)-cost := by
      push_cast
      have := mul_le_mul_of_nonneg_right γ1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) s0)
      dsimp [s] at *
      linarith only [γlo,this]
    have sc := mul_le_mul_of_nonneg_left num (mul_nonneg (pow_nonneg pp (i+1)) he)
    change _ ≤ P.expected (i+1) j e
    change _ ≤ P.expected (i+1) j e+P.u⁻¹*(p^(i+1)*P.initial j e*(K*ζ)) at bound
    dsimp [cost] at sc
    rw [div_eq_inv_mul] at sc
    rw [pow_succ] at sc bound ⊢
    linarith only [sc,bound,z]

end
end DistinctCycleLengths.RateRound.Process
