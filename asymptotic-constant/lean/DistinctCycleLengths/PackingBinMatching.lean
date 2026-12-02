module

public import DistinctCycleLengths.PackingLabels
public import DistinctCycleLengths.PackingPadding

/-! Matching the outcomes of cost bins and projecting away private labels. -/
@[expose] public section
namespace DistinctCycleLengths.PackingLabels
open Finset HadwigerLean HypergraphMatching
open scoped Classical
noncomputable section
variable {B E V : Type*} [Fintype B] [Fintype E] [Fintype V]
variable [DecidableEq B] [DecidableEq E] [DecidableEq V]

theorem match_labels (group : E → B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (slots : E → Finset V)
    (N : B → ℕ) (r : ℕ) (hr : 2≤r) (hs : ∀ e, (slots e).card+1 ≤ r)
    {ξ η α a : ℝ} (hξ : 0<ξ) (hξ₁ : ξ≤1) (hη : 0<η) (hα : 0≤α) (slack : α≤1-η)
    (cap : ∀ b, (N b : ℝ) ≤ α*mass group w b) (cut : 0<a) (heavy : ∀ p : Port N, a ≤ mass group w p.1)
    (unit : ∀ v, load w (fun e => v ∈ slots e) ≤ 1)
    (pair : ∀ u v : V, u ≠ v → α*load w (fun e => u ∈ slots e ∧ v ∈ slots e) ≤ Theorem2.matchingMu r ξ-η)
    (mix : 1/a ≤ Theorem2.matchingMu r ξ-η)
    (L : ℕ) (hL : 0<L) (pool : (α*∑ e,w e)/L ≤ 1-η)
    (poolPair : 1/(L : ℝ) ≤ Theorem2.matchingMu r ξ-η) :
    ∃ M : Finset (Candidate group N), Set.Pairwise (M : Set _) (fun i j =>
      Disjoint (edge group N slots i) (edge group N slots j)) ∧
      ((privateSet N \ M.biUnion (edge group N slots)).card : ℝ) ≤
        ξ*((Fintype.card V : ℝ) + (∑ b, (N b : ℝ)) + r*L) := by
  let own (z : Candidate group N) : V ⊕ Port N := .inr z.1
  let wt : Candidate group N → ℝ := probability group w
  have mass0 (z : Candidate group N) : 0 ≤ wt z := div_nonneg (hw _) (mass_nonneg group w hw _)
  have eqP (p : Port N) : Sum.inr p ∈ (privateSet N : Finset (V ⊕ Port N)) := by simp [privateSet]
  have owner (z : Candidate group N) {v} (hv : v ∈ privateSet N) :
      v ∈ edge group N slots z ↔ own z=v := by
    obtain ⟨p,_,rfl⟩ := mem_map.mp hv
    simp [own]
  have load₁ (v : V) :
      load wt (fun z => Sum.inl v ∈ edge group N slots z) ≤ 1-η := by
    simp only [load,length_mem]
    exact (event_load group w hw N hα cap _).trans
      ((mul_le_mul_of_nonneg_left (unit v) hα).trans (by simpa using slack))
  have mixed (v : V) (p : Port N) :
      load wt (fun z => z.1=p ∧ v ∈ slots z.2.val) ≤ Theorem2.matchingMu r ξ-η :=
    (mixed_load group w hw N p cut (heavy p) _ (unit v)).trans mix
  have allPair (u v : V ⊕ Port N) (ne : u≠v) :
      load wt (fun z => u ∈ edge group N slots z ∧ v ∈ edge group N slots z) ≤ Theorem2.matchingMu r ξ-η := by
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        simp only [length_mem]
        exact (event_load group w hw N hα cap _).trans (pair u v (fun eq => ne (congrArg Sum.inl eq)))
      | inr p => simpa only [length_mem,port_mem,and_comm] using mixed u p
    | inr p =>
      cases v with
      | inl u => simpa only [length_mem,port_mem] using mixed u p
      | inr q =>
        have hn : p ≠ q := fun eq => ne (congrArg Sum.inr eq)
        simp only [load,port_mem]
        have emp : (univ : Finset (Candidate group N)).filter (fun z => z.1=p ∧ z.1=q) = ∅ :=
          filter_eq_empty_iff.mpr (fun _ _ h => hn (h.1.symm.trans h.2))
        rw [emp,sum_empty]
        exact (one_div_nonneg.mpr cut.le).trans mix
  have total := candidate_load group w hw N hα cap (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at total
  obtain ⟨M,hM,miss⟩ := bounded_rank_full_labels (edge group N slots) wt mass0 r hr
    (fun z => by simpa [edge] using hs z.2.val) (privateSet N) own (fun z => eqP z.1) (fun e _ h => owner e h)
    (fun v hv => by
      obtain ⟨p,_,rfl⟩ := mem_map.mp hv
      simpa [fibre,own] using normalized group w N (fun p => cut.trans_le (heavy p)) p)
    hξ hξ₁ hη (fun v hv => by
      cases v with
      | inl v => exact load₁ v
      | inr p => exact (hv (eqP p)).elim) allPair L hL
    ((div_le_div_of_nonneg_right total (Nat.cast_nonneg L)).trans pool) poolPair
  exact ⟨M,hM,by simpa [Port,Fintype.card_sigma] using miss⟩

omit [Fintype V] [Fintype E] in
theorem project_bins (group : E → B) (N : B → ℕ) (slots : E → Finset V)
    (nonempty : ∀ e, (slots e).Nonempty) (M : Finset (Candidate group N))
    (hM : Set.Pairwise (M : Set _) (fun i j => Disjoint (edge group N slots i) (edge group N slots j))) :
    ∃ S : Finset E, Set.Pairwise (S : Set _) (fun e f => Disjoint (slots e) (slots f)) ∧
      ∀ J : Finset B, (S.filter (fun e => group e ∈ J)).card ≤ ∑ b ∈ J, N b ∧
        (∑ b ∈ J, N b) ≤ (S.filter (fun e => group e ∈ J)).card +
          (privateSet N \ M.biUnion (edge group N slots)).card := by
  let orig (z : Candidate group N) := z.2.val
  let label (z : Candidate group N) := z.1
  have inj₁ : Set.InjOn orig M := by
    intro i hi j hj eq
    by_contra neq
    obtain ⟨v,hv⟩ := nonempty (orig i)
    have hvj : v ∈ slots (orig j) := eq ▸ hv
    exact disjoint_left.mp (hM hi hj neq) ((length_mem ..).mpr hv) ((length_mem ..).mpr hvj)
  have inj₂ : Set.InjOn label M := by
    intro i hi j hj eq
    by_contra neq
    exact disjoint_left.mp (hM hi hj neq) ((port_mem ..).mpr (rfl : i.1=i.1)) ((port_mem ..).mpr eq.symm)
  refine ⟨M.image orig,?_,?_⟩
  · rintro e he f hf ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact disjoint_left.mpr (fun v hv hv' => disjoint_left.mp (hM hi hj (fun eq => ne (congrArg orig eq)))
      ((length_mem ..).mpr hv) ((length_mem ..).mpr hv'))
  · intro J
    let A := M.filter (fun z => z.1.1 ∈ J)
    let T := J.sigma (fun b => (univ : Finset (Fin (N b))))
    let used := A.image label
    have sub : used ⊆ T := by
      rintro p hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      exact mem_sigma.mpr ⟨(mem_filter.mp hz).2,mem_univ _⟩
    have eq : (M.image orig).filter (fun e => group e∈J) = A.image orig := by
      rw [filter_image]
      congr 1
      apply filter_congr
      intro z _
      rw [show group (orig z) = z.1.1 from z.2.property]
    have sz : T.card = ∑ b ∈ J, N b := by simp [T,card_sigma]
    have cast₁ : (A.image orig).card = A.card := card_image_of_injOn (inj₁.mono (filter_subset ..))
    have cast₂ : used.card = A.card := card_image_of_injOn (inj₂.mono (filter_subset ..))
    rw [eq,cast₁,← cast₂,← sz]
    refine ⟨card_le_card sub,?_⟩
    have dsub : (T \ used).map (Function.Embedding.inr (α := V)) ⊆ privateSet N \ M.biUnion (edge group N slots) := by
      rintro _ hx
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
      obtain ⟨hpT,hn⟩ := mem_sdiff.mp hp
      refine mem_sdiff.mpr ⟨by simp [privateSet],?_⟩
      rintro ht
      obtain ⟨z,hz,hp'⟩ := mem_biUnion.mp ht
      have pp := (port_mem ..).mp hp'
      apply hn
      refine mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,?_⟩,pp⟩
      rw [pp]; exact (mem_sigma.mp hpT).1
    have bound := card_le_card dsub
    rw [card_map] at bound
    have := card_sdiff_add_card_eq_card sub
    omega

end
end DistinctCycleLengths.PackingLabels
