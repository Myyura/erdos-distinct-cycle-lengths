module
public import DistinctCycleLengths.PackingRounding
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity

/-! Uniformize a bounded-rank hypergraph using shared pools of dummy
vertices. Only rL additional vertices are needed, regardless of the
number of labelled outcomes. Each prescribed dummy coordinate costs 1/L. -/
@[expose] public section
namespace DistinctCycleLengths.HypergraphMatching
open Finset
open scoped Classical
noncomputable section
variable {r L : ℕ}

abbrev Assignment (r L : ℕ) := Fin r → Fin L

def eventCount (S : Finset (Fin r)) (b : Assignment r L) :=
  ((univ : Finset (Assignment r L)).filter fun f => ∀ i ∈ S, f i = b i).card

theorem event_count (S : Finset (Fin r)) (b : Assignment r L) :
    eventCount S b = L^(r-S.card) := by
  let A := (univ : Finset (Assignment r L)).filter (fun f => ∀ i ∈ S, f i = b i)
  let equiv : ↥A ≃ ({i : Fin r // i ∉ S} → Fin L) := {
    toFun := fun f i => f.val i.val
    invFun := fun g => ⟨fun i => if h : i ∈ S then b i else g ⟨i,h⟩, by
      apply mem_filter.mpr
      exact ⟨mem_univ _, fun i hi => dite_eq_left hi⟩⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext i
      change (if h : i ∈ S then b i else f.val i) = f.val i
      split_ifs with h
      · exact ((mem_filter.mp f.property).2 i h).symm
      · rfl
    right_inv := by intro g; funext i; simp [i.property] }
  have h := Fintype.card_congr equiv
  change A.card = _
  rw [← Fintype.card_coe]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe] using h

variable {V E : Type*}

def dummySlots (r : ℕ) (d : ℕ) := (univ : Finset (Fin r)).filter (fun i => i.val < r-d)

theorem card_slots (d : ℕ) : (dummySlots r d).card = r-d := by
  let f : Fin (r-d) ↪ Fin r := Fin.castLEEmb (Nat.sub_le r d)
  have eq : dummySlots r d = univ.map f := by
    ext i
    simp only [dummySlots,mem_filter,mem_univ,true_and,mem_map]
    exact ⟨fun h => ⟨⟨i,h⟩,rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.isLt⟩
  simp [eq]

def padded (edge : E → Finset V) (t : E × Assignment r L) : Finset (V ⊕ (Fin r × Fin L)) :=
  (edge t.1).disjSum ((dummySlots r (edge t.1).card).image (fun j => (j,t.2 j)))

theorem padded_size (edge : E → Finset V) (t : E × Assignment r L) (hr : (edge t.1).card ≤ r) :
    (padded edge t).card = r := by
  rw [padded, card_disjSum,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_slots]
  omega

@[simp] theorem original_mem (edge : E → Finset V) (t : E × Assignment r L) (v : V) :
    Sum.inl v ∈ padded edge t ↔ v ∈ edge t.1 := by simp [padded]

@[simp] theorem dummy_mem (edge : E → Finset V) (t : E × Assignment r L) (j : Fin r) (l : Fin L) :
    Sum.inr (j,l) ∈ padded edge t ↔ j ∈ dummySlots r (edge t.1).card ∧ t.2 j = l := by
  simp [padded]

def spread (w : E → ℝ) (t : E × Assignment r L) := w t.1/(L:ℝ)^r

theorem spread_event (w : E → ℝ) (e : E) (S : Finset (Fin r)) (b : Assignment r L)
    (hL : 0 < L) :
    (∑ f : Assignment r L, if ∀ j ∈ S, f j = b j then spread w (e,f) else 0) =
      w e/(L:ℝ)^S.card := by
  rw [← sum_filter]
  simp only [spread,sum_const,nsmul_eq_mul]
  change (eventCount S b : ℝ)*(w e/(L:ℝ)^r) = _
  rw [event_count,Nat.cast_pow]
  have hS : S.card ≤ r := by simpa using S.card_le_univ
  have eq : (L:ℝ)^r = (L:ℝ)^(r-S.card)*(L:ℝ)^S.card := by rw [← pow_add,Nat.sub_add_cancel hS]
  rw [eq]
  field_simp

theorem original_disjoint (edge : E → Finset V) {a b : E × Assignment r L}
    (h : Disjoint (padded edge a) (padded edge b)) : Disjoint (edge a.1) (edge b.1) :=
  Finset.disjoint_left.mpr (fun v ha hb => Finset.disjoint_left.mp h
    ((original_mem edge a v).mpr ha) ((original_mem edge b v).mpr hb))


variable [Fintype E]

def load (w : E → ℝ) (p : E → Prop) [DecidablePred p] := ∑ e ∈ univ.filter p, w e

theorem load_mono (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {p q : E → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ e, p e → q e) :
    load w p ≤ load w q := sum_le_sum_of_subset_of_nonneg
      (fun e he => mem_filter.mpr ⟨mem_univ _, h e (mem_filter.mp he).2⟩) (fun e _ _ => hw e)

theorem spread_selection (w : E → ℝ) (p : E → Prop) [DecidablePred p] (S : Finset (Fin r))
    (b : Assignment r L) (hL : 0 < L) :
    load (spread w) (fun t => p t.1 ∧ ∀ j ∈ S, t.2 j = b j) = load w p/(L:ℝ)^S.card := by
  unfold load
  rw [sum_filter,Fintype.sum_prod_type,sum_div]
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hp : p e
  · simpa only [hp,true_and,ite_true] using spread_event w e S b hL
  · simp [hp]

private theorem spread_plain (w : E → ℝ) (p : E → Prop) [DecidablePred p] (hL : 0 < L) :
    load (spread (r := r) (L := L) w) (fun t => p t.1) = load w p := by
  let b : Assignment r L := fun _ => ⟨0,hL⟩
  simpa using spread_selection w p ∅ b hL

private theorem spread_one (w : E → ℝ) (p : E → Prop) [DecidablePred p] (j : Fin r) (l : Fin L)
    (hL : 0 < L) :
    load (spread w) (fun t : E × Assignment r L => p t.1 ∧ t.2 j = l) = load w p/L := by
  simpa using spread_selection w p {j} (fun _ => l) hL

private theorem spread_two (w : E → ℝ) (p : E → Prop) [DecidablePred p]
    {j k : Fin r} (hne : j ≠ k) (a b : Fin L) (hL : 0 < L) :
    load (spread w) (fun t : E × Assignment r L => p t.1 ∧ t.2 j = a ∧ t.2 k = b) =
      load w p/(L:ℝ)^2 := by
  let f : Assignment r L := fun i => if i = j then a else b
  simpa [f,hne,hne.symm] using spread_selection w p {j,k} f hL

open HadwigerLean
variable [DecidableEq E] [Fintype V] [DecidableEq V]
theorem bounded_rank_full_labels (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (r : ℕ) (hr : 2 ≤ r) (small : ∀ e, (edge e).card ≤ r)
    (P : Finset V) (owner : E → V) (owns : ∀ e, owner e ∈ P)
    (privateLabel : ∀ e, ∀ v ∈ P, v ∈ edge e ↔ owner e = v)
    (full : ∀ v ∈ P, (∑ e ∈ fibre owner v, w e) = 1)
    {ξ η : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hη : 0 < η)
    (capacity : ∀ v ∉ P, load w (fun e => v ∈ edge e) ≤ 1-η)
    (pairs : ∀ v u : V, v ≠ u →
      load w (fun e => v ∈ edge e ∧ u ∈ edge e) ≤ Theorem2.matchingMu r ξ - η)
    (L : ℕ) (hL : 0 < L) (poolMass : (∑ e,w e)/(L:ℝ) ≤ 1-η)
    (poolPair : 1/(L:ℝ) ≤ Theorem2.matchingMu r ξ-η) :
    ∃ M : Finset E, Set.Pairwise (M : Set E) (fun e f => Disjoint (edge e) (edge f)) ∧
      ((P \ M.biUnion edge).card : ℝ) ≤ ξ*((Fintype.card V : ℝ)+r*L) := by
  let bedge := @padded r L V E edge
  let own (t : E × Assignment r L) : V ⊕ (Fin r × Fin L) := .inl (owner t.1)
  let labels : Finset (V ⊕ (Fin r × Fin L)) := P.map Function.Embedding.inl
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have pos (t : E × Assignment r L) : 0 ≤ spread w t :=
    div_nonneg (hw t.1) (pow_nonneg hL'.le _)
  have full' (v : V) (hv : v ∈ P) : load w (fun e => v ∈ edge e) = 1 := by
    simpa only [load,privateLabel _ _ hv,fibre] using full v hv
  have unit (v : V) : load w (fun e => v ∈ edge e) ≤ 1 := by
    by_cases hv : v ∈ P
    · exact (full' v hv).le
    · exact (capacity v hv).trans (by linarith)
  have total : load w (fun _ => True) = ∑ e,w e := by simp [load]
  have single (j : Fin r) (l : Fin L) :
      load (spread w) (fun t => Sum.inr (j,l) ∈ bedge t) ≤ (∑ e,w e)/(L:ℝ) := by
    simpa only [true_and,total] using
      (load_mono _ pos (p := fun t => Sum.inr (j,l) ∈ bedge t)
        (q := fun t => True ∧ t.2 j = l) (fun t h => ⟨trivial,((dummy_mem ..).mp h).2⟩)).trans_eq
        (spread_one w (fun _ => True) j l hL)
  have mixed (v : V) (j : Fin r) (l : Fin L) :
      load (spread w) (fun t => Sum.inl v ∈ bedge t ∧ Sum.inr (j,l) ∈ bedge t) ≤ 1/L := by
    apply (load_mono _ pos (q := fun t => v ∈ edge t.1 ∧ t.2 j = l)
      (fun t h => ⟨(original_mem ..).mp h.1,((dummy_mem ..).mp h.2).2⟩)).trans
    exact (spread_one w (fun e => v ∈ edge e) j l hL).le.trans (div_le_div_of_nonneg_right (unit v) hL'.le)
  have two (j k : Fin r) (a b : Fin L) (hne : (j,a) ≠ (k,b)) :
      load (spread w) (fun t => Sum.inr (j,a) ∈ bedge t ∧ Sum.inr (k,b) ∈ bedge t) ≤ 1/L := by
    by_cases eq : j = k
    · subst k
      have bad (t : E × Assignment r L) : ¬(Sum.inr (j,a) ∈ bedge t ∧ Sum.inr (j,b) ∈ bedge t) := by
        intro h
        apply hne
        exact Prod.ext rfl (((dummy_mem ..).mp h.1).2.symm.trans ((dummy_mem ..).mp h.2).2)
      simp [load,bad]
    · apply (load_mono _ pos (q := fun t => True ∧ t.2 j = a ∧ t.2 k = b)
        (fun t h => ⟨trivial,((dummy_mem ..).mp h.1).2,((dummy_mem ..).mp h.2).2⟩)).trans
      apply (spread_two w (fun _ => True) eq a b hL).le.trans
      rw [total,pow_two,← div_div]
      exact div_le_div_of_nonneg_right (poolMass.trans (by linarith)) hL'.le
  have cap (v) (hv : v ∉ labels) : load (spread w) (fun t => v ∈ bedge t) ≤ 1-η := by
    rcases v with v|⟨j,l⟩
    · simpa [bedge,spread_plain w _ hL] using
        (spread_plain (r := r) w (fun e => v ∈ edge e) hL).le.trans
          (capacity v (by simpa [labels] using hv))
    · exact (single j l).trans poolMass
  have codeg (v u) (ne : v ≠ u) :
      load (spread w) (fun t => v ∈ bedge t ∧ u ∈ bedge t) ≤ Theorem2.matchingMu r ξ-η := by
    rcases v with v|⟨j,a⟩ <;> rcases u with u|⟨k,b⟩
    · simpa [bedge] using (spread_plain (r := r) w (fun e => v ∈ edge e ∧ u ∈ edge e) hL).le.trans
        (pairs v u (fun h => ne (congrArg Sum.inl h)))
    · exact (mixed v k b).trans poolPair
    · simpa only [and_comm] using (mixed u j a).trans poolPair
    · exact (two j k a b (fun h => ne (congrArg Sum.inr h))).trans poolPair
  obtain ⟨M,hm,hcovered⟩ := weighted_full_labels bedge (spread w) pos r hr
    (fun t => padded_size _ t (small _)) labels own (fun t => by simp [labels,own,owns])
    (by intro t v hv; rcases mem_map.mp hv with ⟨v,hp,rfl⟩; simpa [own,bedge] using privateLabel t.1 v hp)
    (by intro v hv; rcases mem_map.mp hv with ⟨v,hp,rfl⟩
        change load (spread w) (fun t => Sum.inl (owner t.1) = (Sum.inl v : V ⊕ (Fin r × Fin L))) = _
        simp only [Sum.inl.injEq]; exact (spread_plain (r := r) w (fun e => owner e = v) hL).trans (full v hp))
    hξ hξ1 hη cap codeg
  refine ⟨M.image Prod.fst,?_,?_⟩
  · rintro a ha b hb hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact original_disjoint edge (hm hi hj (fun eq => hne (congrArg Prod.fst eq)))
  · have miss : (P \ (M.image Prod.fst).biUnion edge).map Function.Embedding.inl = labels \ M.biUnion bedge := by
      ext (v|v) <;> simp [labels,bedge]
    simpa only [← miss,card_map,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul] using hcovered

end
end DistinctCycleLengths.HypergraphMatching
