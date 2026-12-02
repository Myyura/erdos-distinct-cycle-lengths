module
public import DistinctCycleLengths.RateRepairs

/-! First and mixed second moments after one simultaneous repair. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset HadwigerLean.FiniteBernoulli
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def average (edge : E → Finset V) (active : E → ℝ) (h : ℝ) :=
  expect (expMarkProbability (rate edge active h))

theorem average_eq (edge : E → Finset V) (active : E → ℝ) (h : ℝ) (X : ((E ⊕ V) → Bool) → ℝ) :
    average edge active h X = conditional edge active h ∅ X := by
  have he : survived edge (∅ : Finset V) = Set.univ := by ext; simp [survived,marks]
  simp [conditional,he,probRound,prob_univ,average,HadwigerLean.FiniteBernoulli.expect]

theorem average_candidate_mul (edge : E → Finset V) (active : E → ℝ) (h : ℝ) (S : Finset V) (a : ℝ)
    (X : ((E ⊕ V) → Bool) → ℝ) :
    average edge active h (fun ω => candidate edge h S a ω*X ω) =
      (Real.exp (h*(kappa edge active S-1))*a)*conditional edge active h S X := by
  have hp := survival_positive edge active h S
  have hfac : Real.exp (h*(kappa edge active S-1)) =
      Real.exp (h*((S.card:ℝ)-1)) * probRound edge active h (survived edge S) := by
    rw [survival,← Real.exp_add]; congr 1; ring
  rw [hfac,conditional]
  field_simp [hp.ne']
  unfold average HadwigerLean.FiniteBernoulli.expect
  rw [mul_sum]
  apply sum_congr rfl; intro ω _
  by_cases hs : ω ∈ survived edge S <;> simp [hs,candidate]; ring

theorem average_joint_le (edge : E → Finset V) (active : E → ℝ) (h u D : ℝ)
    (hh : 0 ≤ h) (ha : ∀ e, 0 ≤ active e) (hu : 0 ≤ u)
    (pair : ∀ v x, v ≠ x → pairLoad edge active v x ≤ u)
    (S T : Finset V) (sD : (S.card:ℝ) ≤ D) (tD : (T.card:ℝ) ≤ D)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    average edge active h (fun ω => candidate edge h S a ω*candidate edge h T b ω) ≤
      Real.exp (h*(((S∩T).card:ℝ)-2+2*D^2*u))*(a*b) := by
  rw [average_eq,conditional_product]
  simp only [empty_union,card_empty,Nat.cast_zero,add_zero,kappa,empty_inter,zero_mul,
    tsub_zero,zero_tsub,sum_const_zero]
  have hupp := kappa_le edge active ha u pair (S∪T)
  have cards : ((S∪T).card:ℝ) ≤ 2*D := by
    have z : ((S∪T).card:ℝ) ≤ S.card+T.card := by exact_mod_cast card_union_le S T
    linarith
  have he : ((S∪T).card:ℝ)*(((S∪T).card:ℝ)-1) ≤ 4*D^2 := by
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) _) cards,Nat.cast_nonneg (α := ℝ) (S∪T).card]
  have total : ((S∪T).card:ℝ)+((S∩T).card:ℝ) = S.card+T.card := by exact_mod_cast card_union_add_card_inter S T
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg ha0 hb0)
  apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ hh
  unfold kappa at hupp
  linarith only [total,hupp,mul_le_mul_of_nonneg_right he hu]

theorem average_repair (edge : E → Finset V) (active w : E → ℝ) (h u η δ : ℝ)
    (hh : 0 ≤ h) (ha : ∀ e, 0 ≤ active e) (hw : ∀ e, 0 ≤ w e)
    (hu : 0 < u) (hη : 0 ≤ η) (hδ : δ ≤ 1) (acap : ∀ v, load edge active v ≤ 1)
    (e : E)
    (loss : conditional edge active h (edge e) (fun ω =>
      if singleOK edge (fun f => candidate edge h (edge f) (w f) ω) η (edge e) then 0 else 1) ≤ δ) :
    Real.exp (-h)*(1-δ)/(1+η)*w e ≤
      average edge active h (fun ω =>
        repair edge (fun f => candidate edge h (edge f) (w f) ω) η u e) +
      u⁻¹*(∑ f ∈ univ.filter (fun f => overlaps (edge e) (edge f)),
        average edge active h (fun ω => candidate edge h (edge e) (w e) ω*candidate edge h (edge f) (w f) ω)) := by
  let z (ω : (E ⊕ V) → Bool) (f : E) := candidate edge h (edge f) (w f) ω
  let ok (ω : (E ⊕ V) → Bool) := singleOK edge (z ω) η (edge e)
  let near := univ.filter fun f => overlaps (edge e) (edge f)
  let kept (ω : (E ⊕ V) → Bool) : ℝ := if ok ω then 1 else 0
  let repaired (ω : (E ⊕ V) → Bool) := repair edge (z ω) η u e
  have hz (ω f) : 0 ≤ z ω f := by unfold z candidate; split_ifs <;> simp [mul_nonneg (Real.exp_nonneg _) (hw f)]
  have guarantee : 1-δ ≤ conditional edge active h (edge e) kept := by
    let bad (ω : (E ⊕ V) → Bool) : ℝ := if ok ω then 0 else 1
    change conditional edge active h (edge e) bad ≤ δ at loss
    have form : kept = (fun ω => (0:ℝ) + (-1)*bad ω+1) := by funext ω; by_cases z : ok ω <;> simp [kept,bad,z]
    rw [form,conditional_affine,conditional_const]; linarith
  have hh1 : Real.exp (-h) ≤ Real.exp (h*(kappa edge active (edge e)-1)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hh (kappa_nonneg edge active ha (edge e))]
  have base : Real.exp (-h)*(1-δ)*w e ≤ average edge active h (fun ω => z ω e*kept ω) := by
    rw [show (fun ω => z ω e*kept ω) = (fun ω => candidate edge h (edge e) (w e) ω*kept ω) from rfl,
      average_candidate_mul]
    calc
      _ = (Real.exp (-h)*w e)*(1-δ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hh1 (hw e)) guarantee (by linarith) (mul_nonneg (Real.exp_nonneg _) (hw e))
  have point (ω) : (1+η)⁻¹*(z ω e*kept ω) ≤ repaired ω + u⁻¹*(∑ f ∈ near, z ω e*z ω f) := by
    have rr := repair_ge edge (z ω) (hz ω) η u hη hu e
    change _ - _ ≤ repaired ω at rr
    have hf : (∑ f ∈ near, z ω e*z ω f) = z ω e* (∑ f, if overlaps (edge e) (edge f) then z ω f else 0) := by
      rw [← sum_filter, mul_sum]
    rw [hf]
    by_cases hgood : ok ω
    · rw [ite_eq_left hgood] at rr; simp only [kept,ite_eq_left hgood,mul_one]; rw [div_eq_inv_mul,div_eq_inv_mul] at rr; linarith
    · rw [ite_eq_right hgood] at rr; simp only [kept,ite_eq_right hgood,mul_zero]; rw [div_eq_inv_mul] at rr; linarith
  have mono := conditional_mono edge active h ∅ hh ha acap point
  rw [conditional_scale] at mono
  have plus : (fun ω => repaired ω+u⁻¹*∑ f ∈ near, z ω e*z ω f) =
      (fun ω => repaired ω+u⁻¹*(∑ f ∈ near, z ω e*z ω f)+0) := by simp
  rw [plus,conditional_affine,add_zero,conditional_sum,← average_eq] at mono
  simp_rw [← average_eq] at mono
  change _ ≤ average edge active h repaired+u⁻¹*(∑ f ∈ near, _)
  apply le_trans _ mono
  calc
    _ = (1+η)⁻¹*(Real.exp (-h)*(1-δ)*w e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left base (by positivity)

end
end DistinctCycleLengths.RateRound
