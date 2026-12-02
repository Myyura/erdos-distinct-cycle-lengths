module
public import DistinctCycleLengths.RigidSingleGrowth
public import DistinctCycleLengths.RigidOneRemote
public import DistinctCycleLengths.RigidThreeEdgeRails
public import DistinctCycleLengths.RigidWalkCircuit

/-! A cycle of the old drawing through two distinct marked links is disjoint,
as an element of the cycle family, from every cycle using the new BG link. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F}

theorem old_marked_cycle (simple : M.Simple) (p q : Seg M.inner) (ne : p.1≠q.1) :
    (M.drawnPairs (M.edge p) (M.edge q)).Nonempty := by
  let S := M.normalCore
  have rigid := S.rigid
  have conn : VertexConnectivity S.graph 2 :=
    ⟨lt_trans (by decide : 2<3) rigid.1,fun r hr => rigid.2 r (by omega)⟩
  let e := M.normalTag p.1
  let f := M.normalTag q.1
  obtain ⟨R⟩ := ThreeEdges.rails_of_connectivity conn e f
  have ef : e.val≠f.val := fun h => ne (M.normalTag_injective simple (Subtype.ext h))
  have cycle := cycle_of_walk R.around (R.around_cycle ef)
  have pos : 0 < (cyclePairs (ends S.graph) e f).card := by
    apply card_pos.mpr
    refine ⟨walkEdges R.around,?_⟩
    simp only [cyclePairs,mem_filter,mem_univ,true_and,mem_walkEdges]
    exact ⟨cycle,R.marks⟩
  exact card_pos.mp (pos.trans_le ((M.core_pair_bound simple p.1 q.1).trans (M.draw_count p q)))

namespace Ear
variable (E : M.Ear)

theorem remote_extra (simple : M.Simple) (r t : E.pins.Piece)
    (a : Fin (E.pins.size r+1)) (b : Fin (E.pins.size t+1))
    (diff : E.pins.origin r≠E.pins.origin t) :
    ((cyclePairs E.extended.graph (some r) (some t)).filter (fun s => none∈s)).card+1 ≤
      (E.extended.drawnPairs (E.extended.edge (E.seg r a)) (E.extended.edge (E.seg t b))).card := by
  let N := E.extended
  let A := (cyclePairs N.graph (some r) (some t)).filter (fun s => none∈s)
  let H := N.drawnPairs (N.edge (E.seg r a)) (N.edge (E.seg t b))
  let B := M.drawnPairs (N.edge (E.seg r a)) (N.edge (E.seg t b))
  have distinct : (E.prior r a).1≠(E.prior t b).1 := by simpa only [E.seg_origin] using diff
  obtain ⟨z,old⟩ : B.Nonempty := old_marked_cycle simple (E.prior r a) (E.prior t b) distinct
  have inside : A.image N.drawn⊆H := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    simp only [A,cyclePairs,mem_filter,mem_univ,true_and] at hs
    obtain ⟨⟨hc,hr,ht⟩,_⟩ := hs
    exact N.draw_pair hc (E.seg r a) (E.seg t b) hr ht
  have fresh : z∉A.image N.drawn := by
    intro hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    exact N.outside_old M _ _ E.new_link (mem_filter.mp hs).2 old
  have incl := insert_subset (M.drawn_pairs_mono N E.old_edges _ _ old) inside
  have bound := card_le_card incl
  rw [card_insert_of_notMem fresh,card_image_of_injective _ N.drawn_injective] at bound
  exact bound

end Ear
end DistinctCycleLengths.RigidApex.LinkModel
