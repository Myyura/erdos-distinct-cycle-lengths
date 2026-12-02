module
public import DistinctCycleLengths.RateRound

/-! Isolation probability for a marked edge and deterministic disjointness
of the selected edges in one round. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset HadwigerLean.FiniteBernoulli
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def neighbors (edge : E → Finset V) (e : E) := univ.filter fun f => e ≠ f ∧ ¬Disjoint (edge e) (edge f)

def isolated (edge : E → Finset V) (e : E) : Set ((E ⊕ V) → Bool) :=
  {ω | ω (.inl e) = true ∧ ∀ f ∈ neighbors edge e, ω (.inl f) = false}

omit [Fintype V] in
theorem isolated_disjoint (edge : E → Finset V) (ω : (E ⊕ V) → Bool)
    {e f : E} (ne : e ≠ f) (he : ω ∈ isolated edge e) (hf : ω ∈ isolated edge f) : Disjoint (edge e) (edge f) := by
  by_contra bad
  have h := he.2 f (mem_filter.mpr ⟨mem_univ _,ne,bad⟩); simp [hf.1] at h

omit [Fintype V] in
theorem survive_disjoint (edge : E → Finset V) (ω : (E ⊕ V) → Bool)
    {e : E} {S : Finset V} (sel : ω ∈ isolated edge e) (surv : ω ∈ survived edge S) : Disjoint S (edge e) := by
  by_contra bad
  have mem : Sum.inl e ∈ marks edge S := by simp [marks,bad]
  have h := surv (.inl e) mem; simp [sel.1] at h

theorem isolated_probability (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (e : E) :
    probRound edge w h (isolated edge e) =
      Real.exp (-h*∑ f ∈ neighbors edge e, w f) -
        Real.exp (-h*((∑ f ∈ neighbors edge e, w f)+w e)) := by
  let T : Finset (E ⊕ V) := (neighbors edge e).map Function.Embedding.inl
  have hout : Sum.inl e ∉ T := by simp [T,neighbors]
  let clear (S : Finset (E ⊕ V)) : Set ((E ⊕ V) → Bool) := {ω | ∀ i ∈ S, ω i = false}
  have hsafe (ω) : ω ∈ clear T ↔ ∀ f ∈ neighbors edge e, ω (.inl f) = false := by simp [clear,T]
  have ins (ω) : ω ∈ clear (insert (Sum.inl e) T) ↔ ω (.inl e) = false ∧ ω ∈ clear T := by simp [clear,and_assoc]
  have probsplit : probRound edge w h (isolated edge e) = probRound edge w h (clear T) -
      probRound edge w h (clear (insert (Sum.inl e) T)) := by
    unfold probRound prob
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro ω _
    have ih : ω ∈ isolated edge e ↔ ω (.inl e) = true ∧ ω ∈ clear T := by rw [hsafe]; rfl
    cases he : ω (.inl e) <;> by_cases hs : ω ∈ clear T <;> simp [ih,ins,hs,he]
  have hc (S) : probRound edge w h (clear S) = Real.exp (-(∑ i ∈ S, rate edge w h i)) := prob_all_false_exp _ _
  rw [probsplit,hc,hc,sum_insert hout]
  have hT : ∑ i ∈ T, rate edge w h i = h*∑ f ∈ neighbors edge e, w f := by simp [T,rate,mul_sum]
  rw [hT,rate]; congr 2 <;> ring

omit [Fintype V] in
theorem neighborhood_load (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (cap : ∀ v, load edge w v ≤ 1) (e : E) (nonempty : (edge e).Nonempty) :
    (∑ f ∈ neighbors edge e, w f)+w e ≤ (edge e).card := by
  have hu : insert e (neighbors edge e) = univ.filter fun f => ¬Disjoint (edge e) (edge f) := by
    ext f; simp [neighbors]; constructor
    · rintro (rfl|⟨_,ha⟩)
      · exact not_disjoint_iff.mpr ⟨nonempty.choose,nonempty.choose_spec,nonempty.choose_spec⟩
      · exact ha
    · intro nd; by_cases eq : e = f
      · exact Or.inl eq.symm
      · exact Or.inr ⟨eq,nd⟩
  rw [add_comm,← sum_insert (show e ∉ neighbors edge e by simp [neighbors]),hu,sum_filter]
  calc
    _ ≤ ∑ v ∈ edge e, load edge w v := by
      unfold load; rw [sum_comm]; apply sum_le_sum; intro f _
      by_cases hit : ¬Disjoint (edge e) (edge f)
      · obtain ⟨v,hv,hf⟩ := not_disjoint_iff.mp hit
        rw [ite_eq_left hit]
        exact (show w f = (if v ∈ edge f then w f else 0) by simp [hf]).le.trans
          (single_le_sum (f := fun x => if x ∈ edge f then w f else 0)
            (fun x _ => by split_ifs <;> simp [hw]) hv)
      · rw [ite_eq_right hit]; exact sum_nonneg fun x _ => by split_ifs <;> simp [hw]
    _ ≤ ∑ _v ∈ edge e, (1:ℝ) := sum_le_sum (fun v _ => cap v)
    _ = _ := by simp

theorem isolated_probability_ge (edge : E → Finset V) (w : E → ℝ) (h D : ℝ)
    (hh : 0 ≤ h) (hw : ∀ e, 0 ≤ w e) (cap : ∀ v, load edge w v ≤ 1)
    (e : E) (nonempty : (edge e).Nonempty) (hD : ((edge e).card:ℝ) ≤ D) :
    h*Real.exp (-h*D)*w e ≤ probRound edge w h (isolated edge e) := by
  let y := ∑ f ∈ neighbors edge e, w f
  have ybound : y+w e ≤ D := (neighborhood_load edge w hw cap e nonempty).trans hD
  have he := Real.add_one_le_exp (h*w e)
  have z : Real.exp (-h*y) = Real.exp (h*w e)*Real.exp (-h*(y+w e)) := by rw [← Real.exp_add]; congr 1; ring
  have hp := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-h*(y+w e)))
  have ex : Real.exp (-h*D) ≤ Real.exp (-h*(y+w e)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ybound (neg_nonpos.mpr hh))
  have mono := mul_le_mul_of_nonneg_left ex (mul_nonneg hh (hw e))
  rw [isolated_probability]
  change _ ≤ Real.exp (-h*y)-Real.exp (-h*(y+w e))
  rw [z]
  linarith only [mono,hp]

end
end DistinctCycleLengths.RateRound
