module
public import DistinctCycleLengths.Vendor.HypergraphMatching.FiniteBernoulli
public import Mathlib.Data.Finset.Sum
public import Mathlib.Tactic.Ring

/-! The equalized weighted activation round of Lemma 4.8. Edge marks and
private deletion marks live in a single finite product probability space. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset HadwigerLean.FiniteBernoulli
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def load (edge : E → Finset V) (w : E → ℝ) (v : V) :=
  ∑ e, if v ∈ edge e then w e else 0

def pairLoad (edge : E → Finset V) (w : E → ℝ) (v x : V) :=
  ∑ e, if v ∈ edge e ∧ x ∈ edge e then w e else 0

/-- The correction to an independent-vertex survival exponent. -/
def kappa (edge : E → Finset V) (w : E → ℝ) (S : Finset V) : ℝ :=
  ∑ e, (((S ∩ edge e).card-1 : ℕ):ℝ) * w e

def rate (edge : E → Finset V) (w : E → ℝ) (h : ℝ) : E ⊕ V → ℝ
  | .inl e => h*w e
  | .inr v => h*(1-load edge w v)

def marks (edge : E → Finset V) (S : Finset V) : Finset (E ⊕ V) :=
  (univ.filter (fun e => ¬ Disjoint S (edge e))).disjSum S

def survived (edge : E → Finset V) (S : Finset V) : Set ((E ⊕ V) → Bool) :=
  {ω | ∀ i ∈ marks edge S, ω i = false}

def probRound (edge : E → Finset V) (w : E → ℝ) (h : ℝ) :=
  prob (expMarkProbability (rate edge w h))

omit [DecidableEq E] [Fintype V] in
theorem probabilities_valid (edge : E → Finset V) (w : E → ℝ) (h : ℝ)
    (hh : 0 ≤ h) (hw : ∀ e, 0 ≤ w e) (cap : ∀ v, load edge w v ≤ 1) (i : E ⊕ V) :
    0 ≤ expMarkProbability (rate edge w h) i ∧ expMarkProbability (rate edge w h) i ≤ 1 := by
  apply expMarkProbability_bounds
  rintro (e|v)
  · exact mul_nonneg hh (hw e)
  · exact mul_nonneg hh (sub_nonneg.mpr (cap v))

omit [DecidableEq E] [Fintype V] in
private theorem incidence_sum (edge : E → Finset V) (w : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, load edge w v = ∑ e, ((S ∩ edge e).card:ℝ)*w e := by
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  simp [filter_mem_eq_inter]

omit [DecidableEq E] [Fintype V] in
theorem sum_rate (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V) :
    ∑ i ∈ marks edge S, rate edge w h i = h*((S.card:ℝ)-kappa edge w S) := by
  rw [marks,sum_disjSum]
  simp only [rate,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,incidence_sum,
    kappa,← mul_add]
  congr 1
  rw [sum_filter]
  suffices z : (∑ e, if ¬Disjoint S (edge e) then w e else 0) +
      (∑ e, (((S ∩ edge e).card-1:ℕ):ℝ)*w e) = ∑ e, ((S ∩ edge e).card:ℝ)*w e by linarith
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro e _
  by_cases hdis : Disjoint S (edge e)
  · simp [hdis,disjoint_iff_inter_eq_empty.mp hdis]
  · have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hdis)
    rw [ite_eq_left hdis]
    rw [Nat.cast_sub (by omega : 1 ≤ (S ∩ edge e).card)]
    push_cast; ring

theorem survival (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V) :
    probRound edge w h (survived edge S) = Real.exp (-h*((S.card:ℝ)-kappa edge w S)) := by
  rw [probRound,survived,prob_all_false_exp,sum_rate,neg_mul]

theorem survival_positive (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V) :
    0 < probRound edge w h (survived edge S) := by rw [survival]; positivity

omit [DecidableEq E] [Fintype V] in
theorem kappa_nonneg (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset V) :
    0 ≤ kappa edge w S := sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hw e)

omit [DecidableEq E] [Fintype V] in
theorem kappa_mono (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {S T : Finset V} (hst : S ⊆ T) : kappa edge w S ≤ kappa edge w T := by
  apply sum_le_sum; intro e _
  apply mul_le_mul_of_nonneg_right _ (hw e)
  exact_mod_cast Nat.sub_le_sub_right (card_le_card (inter_subset_inter_right hst)) 1

omit [DecidableEq E] [Fintype V] in
theorem kappa_insert (edge : E → Finset V) (w : E → ℝ) {v : V} {S : Finset V} (hv : v ∉ S) :
    kappa edge w (insert v S) = kappa edge w S +
      ∑ e, if v ∈ edge e ∧ ¬Disjoint S (edge e) then w e else 0 := by
  unfold kappa
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro e _
  by_cases hv' : v ∈ edge e
  · have hins : (insert v S) ∩ edge e = insert v (S ∩ edge e) := by ext; simp [hv']
    rw [hins,card_insert_of_notMem (by simp [hv])]
    by_cases hd : Disjoint S (edge e)
    · simp [disjoint_iff_inter_eq_empty.mp hd,hd]
    · have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
      simp [hv',hd,Nat.cast_sub (by omega : 1 ≤ (S ∩ edge e).card)]
      ring
  · have hins : (insert v S) ∩ edge e = S ∩ edge e := by ext; simp; aesop
    simp [hins,hv']

omit [DecidableEq E] [Fintype V] in
/-- Charging the excess incidence at a new vertex to pairs with the old set. -/
theorem kappa_insert_le (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {v : V} {S : Finset V} (hv : v ∉ S) :
    kappa edge w (insert v S) ≤ kappa edge w S + ∑ x ∈ S, pairLoad edge w v x := by
  rw [kappa_insert edge w hv]
  apply add_le_add_right
  simp only [pairLoad]; rw [sum_comm]
  apply sum_le_sum; intro e _
  by_cases ha : v ∈ edge e ∧ ¬Disjoint S (edge e)
  · obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp ha.2
    rw [ite_eq_left ha]
    exact (show w e = (if v ∈ edge e ∧ x ∈ edge e then w e else 0) by simp [ha.1,hxe]).le.trans
      (single_le_sum (f := fun y => if v ∈ edge e ∧ y ∈ edge e then w e else 0)
        (fun y _ => by split_ifs <;> simp [hw]) hx)
  · rw [ite_eq_right ha]; exact sum_nonneg fun y _ => by split_ifs <;> simp [hw]

omit [DecidableEq E] [Fintype V] in
theorem kappa_le (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (u : ℝ) (pair : ∀ v x, v ≠ x → pairLoad edge w v x ≤ u) (S : Finset V) :
    kappa edge w S ≤ (S.card:ℝ)*((S.card:ℝ)-1)/2*u := by
  induction S using Finset.induction_on with
  | empty => simp [kappa]
  | @insert v S hv ih =>
    apply (kappa_insert_le edge w hw hv).trans
    have h := sum_le_sum (s := S) (f := fun x => pairLoad edge w v x) (g := fun _ => u)
      (fun x hx => pair v x (fun z => hv (z ▸ hx)))
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one]
    simp only [sum_const,nsmul_eq_mul] at h
    linarith only [ih,h]

omit [DecidableEq E] [Fintype V] in
theorem survived_union (edge : E → Finset V) (S T : Finset V) :
    survived edge (S ∪ T) = survived edge S ∩ survived edge T := by
  have hm : marks edge (S ∪ T) = marks edge S ∪ marks edge T := by
    ext i; cases i <;> simp [marks,disjoint_union_left]; tauto
  ext ω
  change (∀ i ∈ marks edge (S ∪ T), ω i = false) ↔ _
  rw [hm,forall_mem_union]
  rfl

end
end DistinctCycleLengths.RateRound
