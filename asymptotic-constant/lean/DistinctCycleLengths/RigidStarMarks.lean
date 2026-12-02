module
public import DistinctCycleLengths.RigidPairGrowth
public import DistinctCycleLengths.RigidAdjacentTriple

/-! Counting the other incident links at a branch where two marked old
links met before the extension. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

def star (v : M.verts) := univ.filter (fun i : M.links => v∈M.label i)

theorem tag_touch (v : M.verts) (i : M.links) :
    (Fintype.equivFin M.verts) v∈(M.normalTag i).val ↔ v∈M.label i := by
  let e := Fintype.equivFin M.verts
  change e v∈s(e (M.graph i).1,e (M.graph i).2) ↔ _
  simp [Sym2.mem_iff,e.injective.eq_iff,label]

theorem star_card (simple : M.Simple) (v : M.verts) :
    (M.star v).card=M.normalCore.graph.degree ((Fintype.equivFin M.verts) v) := by
  let z : Fin M.normalCore.n := (Fintype.equivFin M.verts) v
  let := M.normalCore.graph.incidenceSetFintype z
  let e := M.labelEquiv simple
  let h : M.links ↪ Sym2 (Fin M.normalCore.n) := e.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : (M.star v).map h=M.normalCore.graph.incidenceFinset ((Fintype.equivFin M.verts) v) := by
    ext a
    constructor
    · rintro x;obtain ⟨i,hit,rfl⟩ := mem_map.mp x
      exact SimpleGraph.mem_incidenceFinset.mpr ⟨(e i).property,(M.tag_touch v i).mpr ((mem_filter.mp hit).2)⟩
    · intro x
      obtain ⟨edge,hit⟩ := SimpleGraph.mem_incidenceFinset.mp x
      let f : M.normalCore.Edge := ⟨a,edge⟩
      obtain ⟨i,hi⟩ := e.surjective f
      have ht : (M.normalTag i).val=a := congrArg Subtype.val hi
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(M.tag_touch v i).mp (ht ▸ hit)⟩,ht⟩
  calc
    _ = (M.normalCore.graph.incidenceFinset ((Fintype.equivFin M.verts) v)).card := by simpa only [card_map] using congrArg card eq
    _ = _ := SimpleGraph.card_incidenceFinset_eq_degree ..

theorem adjacent_star_count (simple : M.Simple) (i j : M.links) (diff : i≠j) (v : M.verts)
    (left : v∈M.label i) (right : v∈M.label j) :
    M.excess-(M.star v).card+3≤((cyclePairs M.graph i j).card:ℤ) := by
  let a : Fin M.normalCore.n := (Fintype.equivFin M.verts) v
  obtain ⟨l,hl⟩ := realize_spoke M.normalCore.graph (M.normalTag i) ((M.tag_touch v i).mpr left)
  obtain ⟨r,hr⟩ := realize_spoke M.normalCore.graph (M.normalTag j) ((M.tag_touch v j).mpr right)
  have ne : l≠r := fun h => diff ((M.normalTag_injective simple) (hl.trans (h ▸ hr.symm)))
  have c := adjacent_actual (G := M.normalCore.graph) M.normalCore.rigid a l r ne
  have d := M.core_pair_bound simple i j
  rw [←hl,←hr] at c
  change rank M.normalCore.graph - M.normalCore.graph.degree _ +2 ≤ _ at c
  rw [M.rank_core simple] at c
  have sc : (M.star v).card=M.normalCore.graph.degree a := M.star_card simple v
  omega

theorem adjacent_raw (simple : M.Simple) (i j k : M.links) (diff : i≠j) (v : M.verts)
    (vi : v∈M.label i) (vj : v∈M.label j) (vk : v∉M.label k) :
    ∃ c,Cycle M.graph c ∧ i∈c ∧ j∈c ∧ k∈c := by
  let e := M.labelEquiv simple
  obtain ⟨s,cyc,hi,hj,hk⟩ := adjacent_triple M.normalCore (e i) (e j) (e k) (e.injective.ne diff) _
    ((M.tag_touch v i).mpr vi) ((M.tag_touch v j).mpr vj) (fun h => vk ((M.tag_touch v k).mp h))
  exact ⟨s.map e.symm.toEmbedding,M.core_cycle simple cyc,mem_map.mpr ⟨_,hi,e.symm_apply_apply i⟩,
    mem_map.mpr ⟨_,hj,e.symm_apply_apply j⟩,mem_map.mpr ⟨_,hk,e.symm_apply_apply k⟩⟩

theorem exclude_third {v : M.verts} {i j k : M.links} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (vi : v∈M.label i) (vj : v∈M.label j) (vk : v∈M.label k) {s : Finset M.links}
    (cyc : Cycle M.graph s) (hs : i∈s) (ht : j∈s) : k∉s := by
  intro hu
  let R : Finset M.links := {i,j,k}
  have count : R.card=3 := by simp [R,ij,ik,jk]
  have bound := M.incident_capacity v s cyc R (by simpa [R] using And.intro vi (And.intro vj vk))
    (by simpa [R,insert_subset_iff] using And.intro hs (And.intro ht hu))
  omega

end DistinctCycleLengths.RigidApex.LinkModel
