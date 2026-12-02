module

public import DistinctCycleLengths.ContractEdges
public import DistinctCycleLengths.MeshSubdivisionRows

/-! The forest of zero-length edges used in Lemma 3.3 and the binary
cycle-space injection from its contraction. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision TwoTrees
open scoped BigOperators symmDiff Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n}

/-- A rank payment for deleting edges outside a spanning zero forest:
each deleted edge determines its own distinct all-zero simple cycle. -/
theorem zero_forest (G : Edges m n) (Z : Finset (Fin m)) :
    ∃ F ⊆ Z, Independent G F ∧
      (Z \ F).card ≤ ((cycles G).filter (· ⊆ Z)).card ∧
      ∀ e ∈ Z \ F, ∃ C ∈ cycles G, C \ F = {e} ∧ C ⊆ Z := by
  let good := Z.powerset.filter (Independent G)
  have hem : ∅ ∈ good := by simp [good,Independent]
  obtain ⟨F,hF,maximal⟩ := exists_max_image good card ⟨∅,hem⟩
  obtain ⟨sub,ind⟩ := mem_filter.mp hF
  have FZ := mem_powerset.mp sub
  have ex (e : ↥(Z \ F)) : ∃ C ∈ cycles G, C \ F = {e.val} ∧ C ⊆ Z := by
    obtain ⟨ze,fe⟩ := mem_sdiff.mp e.property
    have extZ := insert_subset ze FZ
    have bad : ¬Independent G (insert e.val F) := by
      intro hi
      have lt := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr extZ,hi⟩)
      rw [card_insert_of_notMem fe] at lt
      omega
    unfold Independent at bad
    push Not at bad
    obtain ⟨C,hC,ev,nonempty⟩ := bad
    have unique (T : Finset (Fin m)) (inc : T ⊆ insert e.val F) (even : EvenEdges G T) :
        T = ∅ ∨ T = C := by
      by_cases ht : e.val ∈ T
      · have ec : e.val ∈ C := by
          by_contra hn
          exact nonempty.ne_empty (ind _ (fun f hf => (mem_insert.mp (hC hf)).resolve_left
            (fun eq => hn (eq ▸ hf))) ev)
        have sub' : T ∆ C ⊆ F := by
          intro f hf
          rcases mem_symmDiff.mp hf with h|h
          · exact (mem_insert.mp (inc h.1)).resolve_left (fun eq => h.2 (eq ▸ ec))
          · exact (mem_insert.mp (hC h.1)).resolve_left (fun eq => h.2 (eq ▸ ht))
        exact Or.inr (symmDiff_eq_empty.mp (ind _ sub' (fun v => by
          rw [boundary_symmetric_difference,even,ev,zero_add])))
      · exact Or.inl (ind _ (fun f hf => (mem_insert.mp (inc hf)).resolve_left
          (fun eq => ht (eq ▸ hf))) even)
    have ec : e.val ∈ C := by
      by_contra hn
      exact nonempty.ne_empty (ind _ (fun f hf => (mem_insert.mp (hC hf)).resolve_left
        (fun eq => hn (eq ▸ hf))) ev)
    refine ⟨C,(mem_cycles_iff G _).mpr (minimal_cycle ⟨nonempty,ev,
      fun T sub' even => unique T (sub'.trans hC) even⟩),?_,hC.trans extZ⟩
    ext f
    constructor
    · intro hf; exact mem_singleton.mpr ((mem_insert.mp (hC (mem_sdiff.mp hf).1)).resolve_right (mem_sdiff.mp hf).2)
    · intro hf; rw [mem_singleton.mp hf]; exact mem_sdiff.mpr ⟨ec,fe⟩
  choose f cycle proj inc using ex
  let code (e : ↥(Z \ F)) : ↥((cycles G).filter (· ⊆ Z)) := ⟨f e,mem_filter.mpr ⟨cycle e,inc e⟩⟩
  have inj : Function.Injective code := by
    intro a b eq
    have eq' : f a = f b := congrArg Subtype.val eq
    exact Subtype.ext (singleton_inj.mp ((proj a).symm.trans ((congrArg (· \ F) eq').trans (proj b))))
  exact ⟨F,FZ,ind,by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective code inj,
    fun e he => ⟨_,cycle ⟨e,he⟩,proj ⟨e,he⟩,inc ⟨e,he⟩⟩⟩

/-- Uniqueness of the even completion on a forest. -/
theorem equal_outside_forest {F A B : Finset (Fin m)} (ind : Independent G F)
    (ha : EvenEdges G A) (hb : EvenEdges G B) (proj : A \ F = B \ F) : A = B := by
  have sub : A ∆ B ⊆ F := by
    intro e he
    by_contra hn
    have eq : e ∈ A ↔ e ∈ B := by
      simpa [hn] using (show e ∈ A \ F ↔ e ∈ B \ F by rw [proj])
    rcases mem_symmDiff.mp he with h|h
    · exact h.2 (eq.mp h.1)
    · exact h.2 (eq.mpr h.1)
  exact symmDiff_eq_empty.mp (ind _ sub (fun v => by rw [boundary_symmetric_difference,ha,hb,zero_add]))

def QuotientEven (G : Edges m n) (F S : Finset (Fin m)) : Prop :=
  Disjoint S F ∧ Circulation (shrink G F) S

def forestLift (G : Edges m n) (F S : Finset (Fin m)) : Finset (Fin m) :=
  if h : QuotientEven G F S then (lift_after_shrink G F S h.1 h.2).choose else ∅

theorem forestLift_spec {F S : Finset (Fin m)} (hs : QuotientEven G F S) :
    forestLift G F S \ F = S ∧ EvenEdges G (forestLift G F S) := by
  simp only [forestLift,hs,dite_true]
  have h := (lift_after_shrink G F S hs.1 hs.2).choose_spec
  exact ⟨h.1,circulation_iff.mp h.2⟩

theorem forestLift_cycle {F S : Finset (Fin m)} (ind : Independent G F) (ds : Disjoint S F)
    (cycle : Circuit (shrink G F) S) : forestLift G F S ∈ cycles G := by
  obtain ⟨proj,even⟩ := forestLift_spec (show QuotientEven G F S from ⟨ds,cycle.2.1⟩)
  apply (mem_cycles_iff G _).mpr
  apply minimal_cycle
  refine ⟨?_,even,?_⟩
  · by_contra! hz
    exact cycle.1.ne_empty (by simpa [hz] using proj.symm)
  · intro T sub ht
    have drop := drop_after_shrink G F T (circulation_iff.mpr ht)
    have inc : T \ F ⊆ S := by
      rw [← proj]; exact fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    rcases cycle.2.2 _ inc drop with h|h
    · exact Or.inl (ind T (sdiff_eq_empty_iff_subset.mp h) ht)
    · exact Or.inr (equal_outside_forest ind ht even (h.trans proj.symm))

theorem forestLift_length {F S : Finset (Fin m)} (hs : QuotientEven G F S)
    (weight : Fin m → ℕ) (zero : ∀ e ∈ F, weight e = 0) :
    ∑ e ∈ forestLift G F S, weight e = ∑ e ∈ S, weight e := by
  let R := forestLift G F S
  calc
    _ = ∑ e ∈ R \ F, weight e := (sum_subset (sdiff_subset ..) (fun e he hn => zero e
      (by by_contra hf; exact hn (mem_sdiff.mpr ⟨he,hf⟩)))).symm
    _ = _ := by rw [show R \ F = S from (forestLift_spec hs).1]

theorem forestLift_inj {F S T : Finset (Fin m)} (hs : QuotientEven G F S) (ht : QuotientEven G F T)
    (h : forestLift G F S = forestLift G F T) : S = T :=
  (forestLift_spec hs).1.symm.trans ((congrArg (· \ F) h).trans (forestLift_spec ht).1)

theorem forestLift_add {F S T : Finset (Fin m)} (ind : Independent G F)
    (hs : QuotientEven G F S) (ht : QuotientEven G F T) :
    QuotientEven G F (S ∆ T) ∧
      forestLift G F (S ∆ T) = forestLift G F S ∆ forestLift G F T := by
  obtain ⟨ps,es⟩ := forestLift_spec hs
  obtain ⟨pt,et⟩ := forestLift_spec ht
  let A := forestLift G F S ∆ forestLift G F T
  have even : EvenEdges G A := fun v => by
    change boundary G (_ ∆ _) v = 0
    rw [boundary_symmetric_difference,es,et,zero_add]
  have proj : A \ F = S ∆ T := by
    rw [← ps,← pt]
    ext e; simp [A,mem_symmDiff]; tauto
  have he : QuotientEven G F (S ∆ T) := by
    rw [← proj]
    exact ⟨Finset.disjoint_sdiff.symm,drop_after_shrink G F A (circulation_iff.mpr even)⟩
  refine ⟨he,equal_outside_forest ind (forestLift_spec he).2 even ((forestLift_spec he).1.trans proj.symm)⟩

end
end DistinctCycleLengths.Mesh.EarCount
