module
public import DistinctCycleLengths.RateMoments
public import DistinctCycleLengths.RateExceptional

/-! The conditional second moment and single-vertex repair estimate of Lemma 4.8. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def candidateLoad (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (v : V) (ω : (E ⊕ V) → Bool) :=
  ∑ e ∈ incident edge v, candidate edge h (edge e) (w e) ω

theorem mean_ge_load (edge : E → Finset V) (active w : E → ℝ) (h : ℝ)
    (hh : 0 ≤ h) (ha : ∀ e, 0 ≤ active e) (hw : ∀ e, 0 ≤ w e)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    load edge w v ≤ conditional edge active h S (candidateLoad edge w h v) := by
  change load edge w v ≤ conditional edge active h S (fun ω => ∑ e ∈ incident edge v, candidate edge h (edge e) (w e) ω)
  rw [← sum_incident,conditional_sum]
  apply sum_le_sum; intro e he
  exact conditional_candidate_ge edge active ha h hh S (edge e)
    ⟨v,mem_inter.mpr ⟨hv,(mem_filter.mp he).2⟩⟩ _ (hw e)

private theorem pair_moment_bound (edge : E → Finset V) (active : E → ℝ) (h u D t b : ℝ)
    (hh : 0 ≤ h) (ha : ∀ e, 0 ≤ active e) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (pair : ∀ v x, v ≠ x → pairLoad edge active v x ≤ u)
    (moderate : Real.exp (h*(9*D^2*u/2)) ≤ 1+t)
    (worst : Real.exp (h*(2*D+9*D^2*u/2)) ≤ b)
    (S T U : Finset V) {v : V} (hS : v ∈ S) (hT : v ∈ T) (hU : v ∈ U)
    (sD : (S.card:ℝ) ≤ D) (tD : (T.card:ℝ) ≤ D) (uD : (U.card:ℝ) ≤ D)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    conditional edge active h S (fun ω => candidate edge h T c ω * candidate edge h U d ω) ≤
      (1+t)*(c*d)+(if exceptional S T U v then b*(c*d) else 0) := by
  have hSTU : ((S∪(T∪U)).card:ℝ) ≤ 3*D := by
    have x : ((T∪U).card:ℝ) ≤ T.card+U.card := by exact_mod_cast card_union_le T U
    have y : ((S∪(T∪U)).card:ℝ) ≤ S.card+(T∪U).card := by exact_mod_cast card_union_le S (T∪U)
    linarith
  have hK := kappa_le edge active ha u pair (S∪(T∪U))
  have hK0 := kappa_nonneg edge active ha S
  have hup : kappa edge active (S∪(T∪U))-kappa edge active S ≤ 9*D^2*u/2 := by
    have hA : 0 ≤ ((S∪(T∪U)).card:ℝ) := Nat.cast_nonneg _
    have he : ((S∪(T∪U)).card:ℝ)*(((S∪(T∪U)).card:ℝ)-1) ≤ 9*D^2 := by
      nlinarith [mul_self_le_mul_self hA hSTU]
    linarith only [hK,hK0,mul_le_mul_of_nonneg_right he hu]
  rw [conditional_product]
  by_cases exc : exceptional S T U v
  · rw [ite_eq_left exc]
    have hCard : (S.card:ℝ) ≤ (S∪(T∪U)).card := by exact_mod_cast card_le_card (subset_union_left (s₁ := S) (s₂ := T∪U))
    have hupp := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show (T.card:ℝ)+U.card-2+S.card-(S∪(T∪U)).card+kappa edge active (S∪(T∪U))-kappa edge active S ≤ 2*D+9*D^2*u/2 by linarith) hh)).trans worst
    exact (mul_le_mul_of_nonneg_right hupp (mul_nonneg hc hd)).trans
      (le_add_of_nonneg_left (mul_nonneg (by linarith) (mul_nonneg hc hd)))
  · rw [ite_eq_right exc,add_zero]
    have hc' : ((S∪(T∪U)).card:ℝ)+2 = S.card+T.card+U.card := by exact_mod_cast regular_card hS hT hU exc
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hc hd)
    apply le_trans _ moderate
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hh
    linarith

theorem conditional_second_moment (edge : E → Finset V) (active w : E → ℝ) (h u D t b : ℝ)
    (hh : 0 ≤ h) (ha : ∀ e, 0 ≤ active e) (hw : ∀ e, 0 ≤ w e)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (apair : ∀ v x, v ≠ x → pairLoad edge active v x ≤ u)
    (wpair : ∀ v x, v ≠ x → pairLoad edge w v x ≤ u)
    (rank : ∀ e, ((edge e).card:ℝ) ≤ D)
    (moderate : Real.exp (h*(9*D^2*u/2)) ≤ 1+t)
    (worst : Real.exp (h*(2*D+9*D^2*u/2)) ≤ b)
    (S : Finset V) (sD : (S.card:ℝ) ≤ D) {v : V} (hv : v ∈ S) :
    conditional edge active h S (fun ω => (candidateLoad edge w h v ω)^2) ≤
      (1+t)*(load edge w v)^2 + b*(3*D*u*load edge w v) := by
  let I := incident edge v
  let X (e : E) := candidate edge h (edge e) (w e)
  have hform : (fun ω => (candidateLoad edge w h v ω)^2) =
      fun ω => ∑ e ∈ I, ∑ f ∈ I, X e ω*X f ω := by
    funext ω; unfold candidateLoad; rw [sq,sum_mul]; apply sum_congr rfl; intro e _; rw [mul_sum]
  rw [hform,conditional_sum]
  simp_rw [conditional_sum]
  let bad (e f : E) : ℝ := if exceptional S (edge e) (edge f) v then w e*w f else 0
  calc
    _ ≤ ∑ e ∈ I, ∑ f ∈ I, ((1+t)*(w e*w f)+b*bad e f) := by
      apply sum_le_sum; intro e he; apply sum_le_sum; intro f hf
      simpa [bad,mul_ite] using pair_moment_bound edge active h u D t b hh ha hu ht apair
        moderate worst S (edge e) (edge f) hv (mem_filter.mp he).2 (mem_filter.mp hf).2
        sD (rank e) (rank f) (hw e) (hw f)
    _ = (1+t)*(load edge w v)^2+b*(∑ e ∈ I, ∑ f ∈ I, bad e f) := by
      simp only [sum_add_distrib,← mul_sum]
      rw [← sum_incident edge w v,sq,sum_mul]
    _ ≤ _ := by gcongr; exact exceptional_mass_le edge w hw u D hu wpair rank S sD v

theorem conditional_variance (edge : E → Finset V) (active w : E → ℝ) (h u D t b : ℝ)
    (hh : 0 ≤ h) (ha : ∀ e, 0 ≤ active e) (hw : ∀ e, 0 ≤ w e)
    (hu : 0 ≤ u) (hD : 0 ≤ D) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (apair : ∀ v x, v ≠ x → pairLoad edge active v x ≤ u)
    (wpair : ∀ v x, v ≠ x → pairLoad edge w v x ≤ u)
    (rank : ∀ e, ((edge e).card:ℝ) ≤ D)
    (moderate : Real.exp (h*(9*D^2*u/2)) ≤ 1+t)
    (worst : Real.exp (h*(2*D+9*D^2*u/2)) ≤ b)
    (S : Finset V) (sD : (S.card:ℝ) ≤ D) {v : V} (hv : v ∈ S) (cap : load edge w v ≤ 1) :
    conditional edge active h S (fun ω => (candidateLoad edge w h v ω-load edge w v)^2) ≤
      t+3*b*D*u := by
  let z := load edge w v
  let X := candidateLoad edge w h v
  have z0 : 0 ≤ z := by rw [show z = ∑ e ∈ incident edge v, w e from (sum_incident edge w v).symm]; exact sum_nonneg fun e _ => hw e
  have z1 : z ≤ 1 := cap
  have m1 := mean_ge_load edge active w h hh ha hw S hv
  have m2 := conditional_second_moment edge active w h u D t b hh ha hw hu ht hb apair wpair rank moderate worst S sD hv
  change z ≤ conditional edge active h S X at m1
  change conditional edge active h S (fun ω => (X ω)^2) ≤ (1+t)*z^2+b*(3*D*u*z) at m2
  have eq : (fun ω => (X ω-z)^2) = (fun ω => (X ω)^2 + (-2*z)*X ω+z^2) := by funext; ring
  change conditional edge active h S (fun ω => (X ω-z)^2) ≤ _
  rw [eq,conditional_affine]
  have hz2 : z^2 ≤ 1 := by nlinarith [mul_self_le_mul_self z0 z1]
  nlinarith only [m2,mul_le_mul_of_nonneg_right m1 z0,
    mul_le_mul_of_nonneg_left hz2 ht,mul_le_mul_of_nonneg_left z1 (show 0 ≤ b*(3*D*u) by positivity)]

end
end DistinctCycleLengths.RateRound
