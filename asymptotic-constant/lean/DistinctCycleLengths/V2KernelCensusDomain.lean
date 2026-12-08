module
public import DistinctCycleLengths.V2SimplePayment
public import DistinctCycleLengths.RigidEdgePairs

/-! Order and degree bounds for the finite census. A rank-nine graph
at the lowest admissible order differs from the complete graph by
exactly one physical edge. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Census
open Finset SimpleGraph RigidApex
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_sieve (rigid : VertexConnectivity G 3) :
    3 * Fintype.card V ≤ 2 * G.edgeFinset.card ∧
    ∀ v, G.degree v + 3 * (Fintype.card V - 1) ≤ 2 * G.edgeFinset.card := by
  classical
  have low (v : V) := degree_lower G rigid v
  constructor
  · have h := sum_le_sum (s := (univ : Finset V)) (fun v _ => low v)
    simpa [mul_comm,G.sum_degrees_eq_twice_card_edges] using h
  · intro v
    have h := sum_le_sum (s := (univ : Finset V).erase v) (fun w _ => low w)
    have whole := sum_erase_add (s := (univ : Finset V)) (fun w => G.degree w) (mem_univ v)
    rw [G.sum_degrees_eq_twice_card_edges] at whole
    simp only [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ v), card_univ] at h
    simpa [mul_comm] using (by omega : G.degree v + (Fintype.card V - 1) * 3 ≤ 2 * G.edgeFinset.card)

theorem rank_nine_orders (rigid : VertexConnectivity G 3) (rank : sizeRank G = 9) :
    6 ≤ Fintype.card V ∧ Fintype.card V ≤ 16 ∧ G.edgeFinset.card = Fintype.card V + 8 := by
  have nz := rigid.1
  have lower := (degree_sieve G rigid).1
  have cap := G.card_edgeFinset_le_card_choose_two
  unfold sizeRank at rank
  have enough : 6 ≤ Fintype.card V := by
    by_contra! h
    have split : Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
    rcases split with four | five
    · rw [four] at cap rank
      norm_num [Nat.choose] at cap
      omega
    · rw [five] at cap rank
      norm_num [Nat.choose] at cap
      omega
  omega

theorem order_six_missing_edge (six : Fintype.card V = 6) (rank : sizeRank G = 9) :
    ∃ a b : V, a ≠ b ∧ ∀ x y, G.Adj x y ↔ x ≠ y ∧ s(x,y) ≠ s(a,b) := by
  classical
  have sub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  have m : G.edgeFinset.card = 14 := by unfold sizeRank at rank; omega
  have top : (⊤ : SimpleGraph V).edgeFinset.card = 15 := by
    rw [card_edgeFinset_top_eq_card_choose_two,six]; decide
  have card : ((⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset).card = 1 := by
    rw [card_sdiff_of_subset sub, top, m]
  obtain ⟨e,he⟩ := card_eq_one.mp card
  have missing (d : Sym2 V) : d ∈ (⊤ : SimpleGraph V).edgeFinset ∧ d ∉ G.edgeFinset ↔ d = e := by
    rw [←mem_sdiff,he,mem_singleton]
  obtain ⟨a,b,rfl⟩ : ∃ a b : V, e=s(a,b) := ⟨e.out.1,e.out.2,e.out_eq.symm⟩
  refine ⟨a,b,?_,?_⟩
  · have := ((missing s(a,b)).mpr rfl).1
    simpa using this
  · intro x y
    change s(x,y) ∈ G.edgeSet ↔ _
    rw [←mem_edgeFinset]
    constructor
    · intro edge
      refine ⟨?_,fun eq => ((missing _).mpr eq).2 edge⟩
      simpa using sub edge
    · rintro ⟨ne,apart⟩
      by_contra absent
      exact apart ((missing _).mp ⟨by simpa using ne,absent⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Relabel a graph with one missing pair by sending the endpoints to the
endpoints of the missing pair in another presentation. -/
theorem missing_pair_isomorphism {W : Type} {H : SimpleGraph W}
    (f : V ≃ W) {a b : V} {u v : W} (ab : a ≠ b) (uv : u ≠ v)
    (left : ∀ x y, G.Adj x y ↔ x ≠ y ∧ s(x,y) ≠ s(a,b))
    (right : ∀ x y, H.Adj x y ↔ x ≠ y ∧ s(x,y) ≠ s(u,v)) :
    Nonempty (G ≃g H) := by
  classical
  let h := f.trans (Equiv.swap (f a) u)
  have ha : h a = u := Equiv.swap_apply_left _ _
  let j := h.trans (Equiv.swap (h b) v)
  have ja : j a = u := by
    change Equiv.swap (h b) v (h a) = u
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne (ha ▸ h.injective.ne ab) uv
  have jb : j b = v := Equiv.swap_apply_left _ _
  refine ⟨⟨j,?_⟩⟩
  intro x y
  rw [left,right,←ja,←jb]
  have ident : s(j x,j y) = s(j a,j b) ↔ s(x,y)=s(a,b) := by
    change j.toEmbedding.sym2Map s(x,y)=j.toEmbedding.sym2Map s(a,b) ↔ _
    exact j.toEmbedding.sym2Map.injective.eq_iff
  simp only [ne_eq,Equiv.apply_eq_iff_eq,ident]

end DistinctCycleLengths.V2.TwoState.Hull.Census
