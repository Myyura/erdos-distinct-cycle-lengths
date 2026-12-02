module
public import DistinctCycleLengths.RigidAmbientDegree
public import DistinctCycleLengths.RigidBlockedTriple

/-! A third core link is usable in a marked cycle unless the actual
three-edge cut has already supplied the desired number of cycles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

def ThreeEdgeTheorem : Prop := ∀ (F : Skeleton) (e f g : F.Edge),disjointEdges F.graph e f →
  g≠e → g≠f → (F.graph.deleteEdges {e.val,f.val,g.val}).Connected →
    ∃ T,Cycle (ends F.graph) T ∧ e∈T ∧ f∈T ∧ g∈T

namespace LinkModel
variable {F : Skeleton} (M : LinkModel F)

theorem third_link (triple : ThreeEdgeTheorem) (simple : M.Simple) (p q : Seg M.inner)
    (apart : M.Separate p.1 q.1) (few : ((M.drawnPairs (M.edge p) (M.edge q)).card:ℤ)<M.excess)
    (r : M.links) (rp : r≠p.1) (rq : r≠q.1) :
    ∃ c,Cycle M.graph c ∧ p.1∈c ∧ q.1∈c ∧ r∈c := by
  let K := M.normalCore
  let t := M.labelEquiv simple
  have independent := M.normal_separate apart
  by_cases conn : (K.graph.deleteEdges {(t p.1).val,(t q.1).val,(t r).val}).Connected
  · obtain ⟨c,hc,pe,qe,re⟩ := triple K (t p.1) (t q.1) (t r) independent
      (t.injective.ne rp) (t.injective.ne rq) conn
    refine ⟨c.map t.symm.toEmbedding,M.core_cycle simple hc,?_,?_,?_⟩
    · exact mem_map.mpr ⟨t p.1,pe,t.symm_apply_apply _⟩
    · exact mem_map.mpr ⟨t q.1,qe,t.symm_apply_apply _⟩
    · exact mem_map.mpr ⟨t r,re,t.symm_apply_apply _⟩
  · have large := blocked_triple_count K.graph K.rigid (t p.1) (t q.1) (t r) independent conn
    have one := M.core_pair_bound simple p.1 q.1
    have two := M.draw_count p q
    change sizeRank M.normalCore.graph-1≤(cyclePairs (ends M.normalCore.graph) (M.normalTag p.1) (M.normalTag q.1)).card at large
    have ex := (rank_eq_cast M.normalCore.graph M.normalCore.rigid).symm.trans (M.rank_core simple)
    omega

theorem failure_few (e f : F.Edge) (bad : ¬M.AmbientProperty e f) :
    ((M.drawnPairs e f).card:ℤ)<M.excess := by
  change ¬M.excess+2≤_ at bad
  have pos := (max_degree_data F.graph F.rigid).1
  omega

def NewLink (old : LinkModel F) (g : M.links) := ∃ t : Fin (M.inner g+1),M.edge ⟨g,t⟩∉Set.range old.edge

theorem outside_old (old : LinkModel F) (e f : F.Edge) {s : Finset M.links} {g : M.links}
    (fresh : M.NewLink old g) (used : g∈s) : M.drawn s∉old.drawnPairs e f := by
  intro inside
  obtain ⟨t,miss⟩ := fresh
  exact miss ((mem_filter.mp inside).2 _ ((M.drawn_segment s ⟨g,t⟩).mpr used))

end LinkModel
end DistinctCycleLengths.RigidApex
