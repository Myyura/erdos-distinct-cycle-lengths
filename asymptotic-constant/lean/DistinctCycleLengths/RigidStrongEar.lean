module
public import DistinctCycleLengths.RigidOneRemote
public import DistinctCycleLengths.RigidSingleGrowth
public import DistinctCycleLengths.RigidThreeEdges

/-! The only new independent pairs in a one-ear expansion arise by
splitting originally adjacent links. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F}

theorem drawnPairs_comm (M : LinkModel F) (e f : F.Edge) : M.drawnPairs e f=M.drawnPairs f e := by
  ext s
  simp only [drawnPairs,cyclePairs,mem_filter,mem_univ,true_and]
  tauto

namespace Ear
variable (E : M.Ear)

theorem strong_single_of_remote (simple : M.Simple) (simpN : E.extended.Simple)
    (remote : ∀ (r t : E.pins.Piece) (a : Fin (E.pins.size r+1)) (b : Fin (E.pins.size t+1))
      (v : M.verts), E.pins.origin r≠E.pins.origin t → v∈M.label (E.pins.origin r) →
      v∈M.label (E.pins.origin t) → .inl v∉E.pins.pair M.graph r → .inl v∉E.pins.pair M.graph t →
      E.extended.excess≤((E.extended.drawnPairs (E.extended.edge (E.seg r a)) (E.extended.edge (E.seg t b))).card:ℤ))
    (p q : Seg M.inner) (prior : M.PairProperty (M.edge p) (M.edge q)) :
    E.extended.PairProperty (M.edge p) (M.edge q) := by
  intro x y ex ey apart
  obtain ⟨⟨r,a⟩,rfl⟩ := E.pins.priorEdge_bijective.2 p
  obtain ⟨⟨t,b⟩,rfl⟩ := E.pins.priorEdge_bijective.2 q
  have xp : x=E.seg r a := E.extended.edge.injective ex
  have yp : y=E.seg t b := E.extended.edge.injective ey
  subst x y
  change E.extended.excess≤((E.extended.drawnPairs (E.extended.edge (E.seg r a)) (E.extended.edge (E.seg t b))).card:ℤ)
  have diff : E.pins.origin r≠E.pins.origin t := by
    intro eq;obtain ⟨v,vr,vt⟩ := E.pins.fragment_meeting M.graph r t eq;exact apart v vr vt
  by_cases old : M.Separate (E.pins.origin r) (E.pins.origin t)
  · by_contra! few
    have pp := prior (E.prior r a) (E.prior t b) rfl rfl (by simpa only [E.seg_origin] using old)
    have gain := M.one_more E.extended lovasz_three_edges simpN E.old_edges (E.seg r a) (E.seg t b)
      apart few none (Option.some_ne_none _).symm (Option.some_ne_none _).symm E.new_link
    have ord := E.excess
    rw [←E.seg_prior,←E.seg_prior] at pp
    omega
  · obtain ⟨v,vr,vt⟩ : ∃ v,v∈M.label (E.pins.origin r) ∧ v∈M.label (E.pins.origin t) := by
      by_contra! dis
      exact old dis
    by_cases nr : .inl v∈E.pins.pair M.graph r
    · exact E.one_remote simple simpN r t a b v diff vr vt nr (apart _ nr)
    · by_cases nt : .inl v∈E.pins.pair M.graph t
      · rw [E.extended.drawnPairs_comm]
        exact E.one_remote simple simpN t r b a v diff.symm vt vr nt nr
      · exact remote r t a b v diff vr vt nr nt

end Ear
end DistinctCycleLengths.RigidApex.LinkModel
