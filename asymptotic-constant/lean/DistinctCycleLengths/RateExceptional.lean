module
public import DistinctCycleLengths.RateRound

/-! The exceptional ordered pairs in the conditional second moment of
Lemma 4.8 are charged to codegrees at the vertex under consideration. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq V]

def incident (edge : E → Finset V) (v : V) := univ.filter fun e => v ∈ edge e

theorem sum_incident (edge : E → Finset V) (w : E → ℝ) (v : V) :
    ∑ e ∈ incident edge v, w e = load edge w v := by simp [incident,sum_filter,load]

def touch (S T : Finset V) (v : V) := ¬Disjoint (S.erase v) T

theorem touch_mass_le (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (u : ℝ) (hu : 0 ≤ u) (pair : ∀ v x, v ≠ x → pairLoad edge w v x ≤ u) (S : Finset V) (v : V) :
    (∑ e ∈ incident edge v, if touch S (edge e) v then w e else 0) ≤ (S.card:ℝ)*u := by
  have h1 : (∑ e ∈ incident edge v, if touch S (edge e) v then w e else 0) ≤
      ∑ x ∈ S.erase v, pairLoad edge w v x := by
    simp only [incident,sum_filter,pairLoad]; rw [sum_comm]
    apply sum_le_sum; intro e _
    by_cases hv : v ∈ edge e
    · rw [ite_eq_left hv]
      by_cases hit : touch S (edge e) v
      · obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp hit
        rw [ite_eq_left hit]
        exact (show w e = (if v ∈ edge e ∧ x ∈ edge e then w e else 0) by simp [hv,hxe]).le.trans
          (single_le_sum (f := fun y => if v ∈ edge e ∧ y ∈ edge e then w e else 0)
            (fun y _ => by split_ifs <;> simp [hw]) hx)
      · rw [ite_eq_right hit]
        exact sum_nonneg fun x _ => by split_ifs <;> simp [hw]
    · simp [hv]
  apply h1.trans
  calc
    _ ≤ ∑ _x ∈ S.erase v, u := sum_le_sum (fun x hx => pair v x (mem_erase.mp hx).1.symm)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (erase_subset v S))) hu

def exceptional (S T U : Finset V) (v : V) :=
  touch S T v ∨ touch S U v ∨ touch T U v

theorem exceptional_mass_le (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (u D : ℝ) (hu : 0 ≤ u) (pair : ∀ v x, v ≠ x → pairLoad edge w v x ≤ u)
    (rank : ∀ e, ((edge e).card:ℝ) ≤ D) (S : Finset V) (hS : (S.card:ℝ) ≤ D) (v : V) :
    (∑ e ∈ incident edge v, ∑ f ∈ incident edge v,
      if exceptional S (edge e) (edge f) v then w e*w f else 0) ≤ 3*D*u*load edge w v := by
  let I := incident edge v
  let a (T : Finset V) (e : E) : ℝ := if touch T (edge e) v then w e else 0
  have hm (T : Finset V) (hT : (T.card:ℝ) ≤ D) : (∑ e ∈ I, a T e) ≤ D*u :=
    (touch_mass_le edge w hw u hu pair T v).trans (mul_le_mul_of_nonneg_right hT hu)
  have hsum : ∑ e ∈ I, w e = load edge w v := sum_incident edge w v
  have hload : 0 ≤ load edge w v := by rw [← hsum]; exact sum_nonneg fun e _ => hw e
  change (∑ e ∈ I, ∑ f ∈ I, _) ≤ _
  calc
    _ ≤ ∑ e ∈ I, ∑ f ∈ I, (a S e*w f+w e*a S f+w e*a (edge e) f) := by
      apply sum_le_sum; intro e _; apply sum_le_sum; intro f _
      unfold exceptional a
      split_ifs <;> first | nlinarith only [mul_nonneg (hw e) (hw f)] | tauto
    _ = ∑ e ∈ I, (a S e*load edge w v+w e*(∑ f ∈ I, a S f)+w e*(∑ f ∈ I, a (edge e) f)) := by
      apply sum_congr rfl; intro e _
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hsum]
    _ ≤ ∑ e ∈ I, (a S e*load edge w v+w e*(D*u)+w e*(D*u)) := by
      apply sum_le_sum; intro e _
      gcongr
      · exact hw e
      · exact hm S hS
      · exact hw e
      · exact hm _ (rank e)
    _ = (∑ e ∈ I, a S e)*load edge w v+load edge w v*(D*u)+load edge w v*(D*u) := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,hsum]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (hm S hS) hload]

theorem inter_singleton_of_no_touch {S T : Finset V} {v : V} (hs : v ∈ S) (ht : v ∈ T)
    (none : ¬touch S T v) : S∩T = {v} := by
  ext x; simp only [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hx,hy⟩; by_contra hne
    exact none (not_disjoint_iff.mpr ⟨x,mem_erase.mpr ⟨hne,hx⟩,hy⟩)
  · rintro rfl; exact ⟨hs,ht⟩

theorem regular_card {S T U : Finset V} {v : V} (hS : v ∈ S) (hT : v ∈ T) (hU : v ∈ U)
    (he : ¬exceptional S T U v) :
    (S∪(T∪U)).card+2 = S.card+T.card+U.card := by
  have hTU := inter_singleton_of_no_touch hT hU (fun z => he (Or.inr (Or.inr z)))
  have hST := inter_singleton_of_no_touch hS hT (fun z => he (Or.inl z))
  have hSU := inter_singleton_of_no_touch hS hU (fun z => he (Or.inr (Or.inl z)))
  have hSTU : S∩(T∪U) = {v} := by rw [inter_union_distrib_left,hST,hSU,union_idempotent]
  have z := card_union_add_card_inter T U
  have zz := card_union_add_card_inter S (T∪U)
  simp only [hTU,hSTU,card_singleton] at z zz
  omega

end
end DistinctCycleLengths.RateRound
