module
public import DistinctCycleLengths.RigidThirdLink

/-! Counting newly occupied cycles in a one-ear extension and in the
extension which adds three spokes at a fresh branch vertex. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} (M N : LinkModel F)

theorem one_more (triple : ThreeEdgeTheorem) (simple : N.Simple) (old : Set.range M.edge ⊆ Set.range N.edge)
    (p q : Seg N.inner) (apart : N.Separate p.1 q.1) (few : ((N.drawnPairs (N.edge p) (N.edge q)).card:ℤ)<N.excess)
    (r : N.links) (rp : r≠p.1) (rq : r≠q.1) (fresh : N.NewLink M r) :
    (M.drawnPairs (N.edge p) (N.edge q)).card+1≤(N.drawnPairs (N.edge p) (N.edge q)).card := by
  obtain ⟨s,cyc,hp,hq,hr⟩ := N.third_link triple simple p q apart few r rp rq
  have inside := N.draw_pair cyc p q hp hq
  have outside := N.outside_old M (N.edge p) (N.edge q) fresh hr
  have sub := M.drawn_pairs_mono N old (N.edge p) (N.edge q)
  exact (card_insert_of_notMem outside) ▸ card_le_card (insert_subset inside sub)

theorem incident_capacity (v : N.verts) (s : Finset N.links) (cyc : Cycle N.graph s)
    (R : Finset N.links) (touch : ∀ i∈R,v∈N.label i) (all : R⊆s) : R.card≤2 := by
  let term (i : N.links) : ℕ := (if (N.graph i).1=v then 1 else 0) + (if (N.graph i).2=v then 1 else 0)
  have pos (i) (hi : i∈R) : 1 ≤ term i := by
    rcases Sym2.mem_iff.mp (touch i hi) with h|h
    · simp [term,h.symm]
    · simp [term,h.symm]
  have first : R.card≤∑ i∈R,term i := by
    rw [card_eq_sum_ones];exact sum_le_sum pos
  have next : ∑ i∈R,term i≤degree N.graph s v := sum_le_sum_of_subset all
  rcases cyc.2 v with h|h <;> omega

theorem two_more (triple : ThreeEdgeTheorem) (simple : N.Simple) (old : Set.range M.edge ⊆ Set.range N.edge)
    (p q : Seg N.inner) (apart : N.Separate p.1 q.1) (few : ((N.drawnPairs (N.edge p) (N.edge q)).card:ℤ)<N.excess)
    (R : Finset N.links) (three : 3≤R.card) (v : N.verts) (touch : ∀ i∈R,v∈N.label i)
    (fresh : ∀ i∈R,i≠p.1 ∧ i≠q.1 ∧ N.NewLink M i) :
    (M.drawnPairs (N.edge p) (N.edge q)).card+2≤(N.drawnPairs (N.edge p) (N.edge q)).card := by
  let A := M.drawnPairs (N.edge p) (N.edge q)
  let B := N.drawnPairs (N.edge p) (N.edge q)
  have hs : A⊆B := M.drawn_pairs_mono N old _ _
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<R.card)
  have step (k) (hk : k∈R) : ∃ s,Cycle N.graph s ∧ k∈s ∧ N.drawn s∈B ∧ N.drawn s∉A := by
    obtain ⟨rp,rq,new⟩ := fresh k hk
    obtain ⟨s,cyc,hp,hq,hr⟩ := N.third_link triple simple p q apart few k rp rq
    exact ⟨s,cyc,hr,N.draw_pair cyc p q hp hq,N.outside_old M _ _ new hr⟩
  obtain ⟨s,cyc,_,inB,outA⟩ := step i hi
  obtain ⟨j,jR,js⟩ : ∃ j∈R,j∉s := by
    by_contra! all
    have := N.incident_capacity v s cyc R touch all
    omega
  obtain ⟨t,_,jt,tB,tA⟩ := step j jR
  have ne : N.drawn t≠N.drawn s := fun h => js ((N.drawn_injective h) ▸ jt)
  have extra : 2≤(B\A).card := one_lt_card.mpr ⟨_,mem_sdiff.mpr ⟨tB,tA⟩,_,mem_sdiff.mpr ⟨inB,outA⟩,ne⟩
  have exactSize := card_sdiff_add_card_eq_card hs
  change A.card+2≤B.card
  omega

end DistinctCycleLengths.RigidApex.LinkModel
