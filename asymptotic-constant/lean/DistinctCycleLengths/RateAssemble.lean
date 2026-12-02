module
public import DistinctCycleLengths.RateStage
public import DistinctCycleLengths.PackedGraphs
public import DistinctCycleLengths.Padding

/-! A matched set of genuine subdivisions pays for all vertices with
different budget labels; its disjoint length slots permit bridge assembly. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Finset Mesh Mesh.Subdivision PackingGeom
open scoped Classical
noncomputable section

theorem Stage.piece {A : Stage} {k H v : ℕ} (hv : 0 < v) (z : A.Sampled k H v) :
    A.score z = 0 ∨ ∃ P : Piece, (rank P.graph:ℝ) = A.score z ∧
      P.n ≤ v*(A.edge z).toRight.card ∧ P.lengths ⊆ (↑(A.edge z).toLeft : Set ℕ) := by
  by_cases h : legal (A.graph z.1) z.2
  · right
    let d (e : Fin (A.m z.1)) := (z.2.1 e).val
    obtain ⟨P,pn,_,pr,pl⟩ := subdivided_piece (A.graph z.1) (A.source_properties z.1).1 d
      (fun e => by have h3 := h.1.1 e; change 3 ≤ d e+1 at h3; omega) h.1.2
    refine ⟨P,?_,?_,?_⟩
    · rw [Stage.score,ite_eq_left h,pr]; rfl
    · have count : (A.edge z).toRight.card = ticket v z.2.1 := by
        simp only [Stage.edge,labels,RateOverlap.slots,toRight_disjSum]
        rw [card_image_of_injective _ h.2,card_univ,Fintype.card_fin]
      rw [count]
      apply le_trans _ (ticket_cost v hv z.2.1).1
      rw [pn]
      change A.n z.1+∑ e, d e ≤ ∑ e, (d e+1)
      rw [sum_add_distrib]; simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      have rank0 := (A.source_properties z.1).2.1
      change 0 < A.m z.1+1-A.n z.1 at rank0
      omega
    · intro l hl
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (pl hl)
      simp only [Stage.edge,labels,RateOverlap.slots,toLeft_disjSum,SetLike.mem_coe,mem_image,mem_univ,true_and]
      exact ⟨⟨u,hu⟩,rfl⟩
  · exact Or.inl (by simp [Stage.score,h])

theorem realize_matching {E : Type*} [DecidableEq E] {n H v : ℕ} (hn : 0 < n)
    (paid : v*H ≤ n) (ed : E → Finset (ℕ ⊕ Fin H)) (score : E → ℝ)
    (realize : ∀ e, score e=0 ∨ ∃ P : Piece, (rank P.graph:ℝ)=score e ∧
      P.n ≤ v*(ed e).toRight.card ∧ P.lengths ⊆ (↑(ed e).toLeft : Set ℕ))
    (M : Finset E) (matchM : (M : Set E).Pairwise (fun e f => Disjoint (ed e) (ed f))) :
    ∑ e ∈ M, score e ≤ (extremalEdges n : ℝ)+1-n := by
  let S := M.filter (fun e => score e≠0)
  have eq : ∑ e ∈ S, score e = ∑ e ∈ M, score e := by
    apply sum_subset (filter_subset _ _)
    intro e he h; by_contra ne; exact h (mem_filter.mpr ⟨he,ne⟩)
  rw [← eq,← sum_coe_sort S score]
  by_cases nonempty : S.Nonempty
  · let i := fun e : ↥S => e.val
    have subs (e : ↥S) : i e ∈ M := (mem_filter.mp e.property).1
    have legalP (e : ↥S) := (realize (i e)).resolve_left (mem_filter.mp e.property).2
    choose piece spec using legalP
    have dis (e f : ↥S) (ne : e ≠ f) : Disjoint (ed (i e)) (ed (i f)) :=
      matchM (subs e) (subs f) (fun h => ne (Subtype.ext h))
    have left : (Set.univ : Set ↥S).Pairwise (fun e f => Disjoint (piece e).lengths (piece f).lengths) := by
      intro e _ f _ ne
      apply Set.disjoint_left.mpr; intro l hl hr
      have a : Sum.inl l ∈ ed (i e) := (mem_toLeft.mp ((spec e).2.2 hl))
      have b : Sum.inl l ∈ ed (i f) := (mem_toLeft.mp ((spec f).2.2 hr))
      exact disjoint_left.mp (dis e f ne) a b
    have right : (Set.univ : Set ↥S).Pairwise (fun e f => Disjoint (ed (i e)).toRight (ed (i f)).toRight) := by
      intro e _ f _ ne; apply disjoint_left.mpr; intro l hl hr
      exact disjoint_left.mp (dis e f ne) (mem_toRight.mp hl) (mem_toRight.mp hr)
    let _ : Nonempty ↥S := ⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩
    obtain ⟨P,horder,hrank,_⟩ := Piece.assemble piece univ univ_nonempty (by simpa using left)
    have budgets : (∑ e : ↥S, (ed (i e)).toRight.card) ≤ H := by
      rw [← card_biUnion (by intro e _ f _ ne; exact right (Set.mem_univ _) (Set.mem_univ _) ne)]
      simpa using card_le_univ (univ.biUnion (fun e : ↥S => (ed (i e)).toRight))
    have order : P.n ≤ n := by
      rw [horder]
      exact (sum_le_sum (s := univ) (fun e _ => (spec e).2.1)).trans
        ((mul_sum ..).ge.trans ((Nat.mul_le_mul_left v budgets).trans paid))
    have exactRank : (rank P.graph:ℝ) = ∑ e : ↥S, score e.val := by rw [hrank,Nat.cast_sum]; exact sum_congr rfl (fun e _ => (spec e).1)
    rw [← exactRank,rank_eq_of_connected P.connected]
    have ppos : 0 < P.n := Fin.pos_iff_nonempty.mpr P.connected.nonempty
    have cap := pad_surplus ppos order
    have ec := edgeCount_le_extremalEdges P.distinct
    exact_mod_cast (show (edgeCount P.graph:ℤ)+1-P.n ≤ (extremalEdges n:ℤ)+1-n by omega)
  · have empty := not_nonempty_iff_eq_empty.mp nonempty
    have e : IsEmpty ↥S := ⟨fun a => by have h := a.property; simp [empty] at h⟩
    have z : ∑ e : ↥S, score e.val = 0 := sum_eq_zero (fun a _ => e.false a |>.elim)
    rw [z]
    have lo := pad_surplus (by decide : 0<1) hn
    exact_mod_cast (show (0:ℤ) ≤ (extremalEdges n:ℤ)+1-n by omega)

end
end DistinctCycleLengths.RateList
