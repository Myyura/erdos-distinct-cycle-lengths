module
public import DistinctCycleLengths.RateVariance

/-! Simultaneous single-label and pair repairs for every unexpired list. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq V]

def singleOK (edge : E → Finset V) (z : E → ℝ) (η : ℝ) (S : Finset V) :=
  ∀ v ∈ S, load edge z v ≤ 1+η

def pairOK (edge : E → Finset V) (z : E → ℝ) (u : ℝ) (S : Finset V) :=
  ∀ v ∈ S, ∀ x ∈ S, v ≠ x → pairLoad edge z v x ≤ u

def repair (edge : E → Finset V) (z : E → ℝ) (η u : ℝ) (e : E) : ℝ :=
  if singleOK edge z η (edge e) ∧ pairOK edge z u (edge e) then z e/(1+η) else 0

theorem repairs_bounded (edge : E → Finset V) (z : E → ℝ) (hz : ∀ e, 0 ≤ z e)
    (η u : ℝ) (hη : 0 ≤ η) (hu : 0 ≤ u) :
    (∀ e, 0 ≤ repair edge z η u e ∧ repair edge z η u e ≤ z e) ∧
    (∀ v, load edge (repair edge z η u) v ≤ 1) ∧
    (∀ v x, v ≠ x → pairLoad edge (repair edge z η u) v x ≤ u) := by
  have h_one : 0 < 1+η := by linarith
  have hsmall (e) : repair edge z η u e ≤ z e/(1+η) := by
    unfold repair; split_ifs <;> simp [div_nonneg (hz e) h_one.le]
  have he (e) : 0 ≤ repair edge z η u e ∧ repair edge z η u e ≤ z e := by
    constructor
    · unfold repair; split_ifs <;> simp [div_nonneg (hz e) h_one.le]
    · exact (hsmall e).trans (div_le_self (hz e) (by linarith))
  refine ⟨he,?_,?_⟩
  · intro v
    by_cases ok : load edge z v ≤ 1+η
    · calc
        _ ≤ (∑ e, if v ∈ edge e then z e else 0)/(1+η) := by
          rw [sum_div]; apply sum_le_sum; intro e _
          by_cases hv : v ∈ edge e <;> simp [hv,hsmall]
        _ ≤ 1 := (div_le_one h_one).mpr ok
    · have zero : load edge (repair edge z η u) v = 0 := by
        apply sum_eq_zero; intro e _
        by_cases hv : v ∈ edge e
        · have hn : ¬ (singleOK edge z η (edge e) ∧ pairOK edge z u (edge e)) := fun t => ok (t.1 v hv)
          simp [hv,repair,hn]
        · simp [hv]
      rw [zero]; norm_num
  · intro v x hne
    by_cases ok : pairLoad edge z v x ≤ u
    · apply le_trans _ ok
      apply sum_le_sum; intro e _
      by_cases hi : v ∈ edge e ∧ x ∈ edge e <;> simp [hi,(he e).2]
    · have zero : pairLoad edge (repair edge z η u) v x = 0 := by
        apply sum_eq_zero; intro e _
        by_cases hi : v ∈ edge e ∧ x ∈ edge e
        · have hn : ¬ (singleOK edge z η (edge e) ∧ pairOK edge z u (edge e)) :=
            fun t => ok (t.2 v hi.1 x hi.2 hne)
          simp [hi,repair,hn]
        · simp [hi]
      rw [zero]; exact hu

def overlaps (S T : Finset V) := 2 ≤ (S∩T).card

theorem pair_charge (edge : E → Finset V) (z : E → ℝ) (hz : ∀ e, 0 ≤ z e)
    (u : ℝ) (S : Finset V) (fail : ¬pairOK edge z u S) :
    u ≤ ∑ e, if overlaps S (edge e) then z e else 0 := by
  unfold pairOK at fail; push Not at fail
  obtain ⟨v,hv,x,hx,ne,bad⟩ := fail
  apply bad.le.trans; unfold pairLoad
  apply sum_le_sum; intro e _
  by_cases hit : v ∈ edge e ∧ x ∈ edge e
  · have h2 : overlaps S (edge e) := by
      apply one_lt_card.mpr ⟨v,mem_inter.mpr ⟨hv,hit.1⟩,x,mem_inter.mpr ⟨hx,hit.2⟩,ne⟩
    simp [hit,h2]
  · simp only [ite_eq_right hit]; split_ifs <;> simp [hz]

/-- One pair charge controls all of a fixed candidate's overloaded pairs,
even when many different pairs cause the same deletion. -/
theorem repair_ge (edge : E → Finset V) (z : E → ℝ) (hz : ∀ e, 0 ≤ z e)
    (η u : ℝ) (hη : 0 ≤ η) (hu : 0 < u) (e : E) :
    (if singleOK edge z η (edge e) then z e/(1+η) else 0) -
      (z e/u)*(∑ f, if overlaps (edge e) (edge f) then z f else 0) ≤ repair edge z η u e := by
  have hs : 0 ≤ ∑ f, if overlaps (edge e) (edge f) then z f else 0 :=
    sum_nonneg fun f _ => by split_ifs <;> simp [hz]
  have hh := mul_nonneg (div_nonneg (hz e) hu.le) hs
  unfold repair
  by_cases ok : singleOK edge z η (edge e)
  · by_cases p : pairOK edge z u (edge e)
    · simp [ok,p,hh]
    · simp only [ok,p,and_false,ite_true,ite_false]
      have charge := pair_charge edge z hz u (edge e) p
      have := mul_le_mul_of_nonneg_left charge (div_nonneg (hz e) hu.le)
      rw [div_mul_cancel₀ _ hu.ne'] at this
      linarith only [(div_le_self (hz e) (by linarith : 1 ≤ 1+η)),this]
  · simp [ok,hh]

variable [DecidableEq E] [Fintype V]

theorem conditional_scale (edge : E → Finset V) (active : E → ℝ) (h : ℝ) (S : Finset V)
    (a : ℝ) (Y : ((E ⊕ V) → Bool) → ℝ) :
    conditional edge active h S (fun ω => a*Y ω) = a*conditional edge active h S Y := by
  simpa [conditional_const] using conditional_affine edge active h S (fun _ => 0) Y a 0

theorem single_repair_probability (edge : E → Finset V) (active w : E → ℝ) (h u D t b η : ℝ)
    (hh : 0 ≤ h) (ha : ∀ e, 0 ≤ active e) (hw : ∀ e, 0 ≤ w e)
    (hu : 0 ≤ u) (hD : 0 ≤ D) (ht : 0 ≤ t) (hb : 0 ≤ b) (hη : 0 < η)
    (acap : ∀ v, load edge active v ≤ 1) (wcap : ∀ v, load edge w v ≤ 1)
    (apair : ∀ v x, v ≠ x → pairLoad edge active v x ≤ u)
    (wpair : ∀ v x, v ≠ x → pairLoad edge w v x ≤ u)
    (rank : ∀ e, ((edge e).card:ℝ) ≤ D)
    (moderate : Real.exp (h*(9*D^2*u/2)) ≤ 1+t)
    (worst : Real.exp (h*(2*D+9*D^2*u/2)) ≤ b)
    (S : Finset V) (sD : (S.card:ℝ) ≤ D) :
    conditional edge active h S
      (fun ω => if singleOK edge (fun e => candidate edge h (edge e) (w e) ω) η S then 0 else 1)
      ≤ D*(t+3*b*D*u)/η^2 := by
  let loss (v : V) (ω : (E ⊕ V) → Bool) := (candidateLoad edge w h v ω-load edge w v)^2
  let pass (ω : (E ⊕ V) → Bool) := singleOK edge (fun e => candidate edge h (edge e) (w e) ω) η S
  have hη2 := sq_pos_of_pos hη
  have bound (ω) : (if pass ω then (0:ℝ) else 1) ≤ (η^2)⁻¹*∑ v ∈ S, loss v ω := by
    have hn (v) : 0 ≤ loss v ω := sq_nonneg _
    by_cases good : pass ω
    · simp only [ite_eq_left good]; exact mul_nonneg (inv_nonneg.mpr hη2.le) (sum_nonneg fun v _ => hn v)
    · change ¬singleOK _ _ _ _ at good
      have fail := good; unfold singleOK at fail; push Not at fail
      obtain ⟨v,hv,high⟩ := fail
      rw [show (if pass ω then (0:ℝ) else 1) = 1 by simp [pass,good]]
      have hL : 1+η < candidateLoad edge w h v ω := by
        simpa [candidateLoad,← sum_incident] using high
      have gap : η ≤ candidateLoad edge w h v ω-load edge w v := by linarith [wcap v]
      have low : η^2 ≤ loss v ω := by apply pow_le_pow_left₀ hη.le gap
      have total := low.trans (single_le_sum (fun x _ => hn x) hv)
      calc
        1 = (η^2)⁻¹*(η^2) := (inv_mul_cancel₀ hη2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left total (inv_nonneg.mpr hη2.le)
  apply (conditional_mono edge active h S hh ha acap bound).trans
  rw [conditional_scale,conditional_sum]
  have sums := sum_le_sum (s := S) (f := fun v => conditional edge active h S (loss v))
    (g := fun _ => t+3*b*D*u) (fun v hv =>
      conditional_variance edge active w h u D t b hh ha hw hu hD ht hb apair wpair rank moderate worst S sD hv (wcap v))
  simp only [sum_const,nsmul_eq_mul] at sums
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hη2.le)
  exact sums.trans (mul_le_mul_of_nonneg_right sD (by positivity))

end
end DistinctCycleLengths.RateRound
