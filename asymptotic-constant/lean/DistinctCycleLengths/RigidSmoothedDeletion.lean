module
public import DistinctCycleLengths.RigidEdgeDeletion
public import DistinctCycleLengths.MeshSubdivisionGraph

/-! A removable edge in the ordinary graph-theoretic sense. After deletion,
the surviving graph is a subdivision of a multigraph whose simplification
is a 3-connected simple graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical

structure SmoothedDeletion (F : Skeleton) (e : F.Edge) where
  core : Skeleton
  links : Type
  [linkFin : Fintype links]
  tag : links → core.Edge
  onto : Function.Surjective tag
  inner : links → ℕ
  vertex : Node (Fin core.n) inner ≃ Fin F.n
  edge : Seg inner ≃ (eraseEdge F.graph e).edgeSet
  ends_eq : ∀ s, let p := segments (fun i => ends core.graph (tag i)) inner s
    s(vertex p.1,vertex p.2)=(edge s).val

attribute [instance] SmoothedDeletion.linkFin
namespace SmoothedDeletion
variable {F : Skeleton} {e : F.Edge} (D : SmoothedDeletion F e)

abbrev graph := fun i => ends D.core.graph (D.tag i)
abbrev raw (s : Seg D.inner) : Sym2 (Fin F.n) := (D.edge s).val

theorem short_ends (i : D.links) (hi : D.inner i=0) :
    D.raw ⟨i,0⟩=s(D.vertex (.inl (D.graph i).1),D.vertex (.inl (D.graph i).2)) := by
  have z : (0 : Fin (D.inner i+1))=Fin.last (D.inner i) := Fin.ext (by simp [hi])
  have right : (segments D.graph D.inner ⟨i,0⟩).2 = .inl (D.graph i).2 := by
    rw [z];simp [segments]
  unfold raw
  rw [←D.ends_eq]
  change s(D.vertex (.inl (D.graph i).1),D.vertex (segments D.graph D.inner ⟨i,0⟩).2)=_
  rw [right]

theorem short_injective : Set.InjOn D.tag {i | D.inner i=0} := by
  intro i hi j hj ij
  have si := D.short_ends i hi
  have sj := D.short_ends j hj
  have eq : D.raw ⟨i,0⟩ = D.raw ⟨j,0⟩ := by
    rw [si,sj];simp only [graph,ij]
  exact congrArg Sigma.fst (D.edge.injective (Subtype.ext eq))

theorem internal_on_removed (i : D.links) (j : Fin (D.inner i)) :
    D.vertex (.inr ⟨i,j⟩) ∈ e.val := by
  classical
  let x := D.vertex (.inr ⟨i,j⟩)
  by_contra missing
  have cover : F.graph.incidenceFinset x ⊆ {D.raw ⟨i,j.succ⟩,D.raw ⟨i,j.castSucc⟩} := by
    intro f hf
    have mem := (SimpleGraph.mem_incidenceFinset (G := F.graph)).mp hf
    have ne : f≠e.val := fun h => missing (h ▸ mem.2)
    let f' : (eraseEdge F.graph e).edgeSet := ⟨f,(edge_survives ..).mpr ⟨mem.1,ne⟩⟩
    let t := D.edge.symm f'
    have eq : D.raw t=f := congrArg Subtype.val (D.edge.apply_symm_apply f')
    have hit : x ∈ D.raw t := eq ▸ mem.2
    unfold raw at hit
    rw [←D.ends_eq] at hit
    rcases Sym2.mem_iff.mp hit with h|h
    · have ts := (start_internal D.graph D.inner t i j).mp (D.vertex.injective h.symm)
      rw [←eq,ts];simp
    · have ts := (end_internal D.graph D.inner t i j).mp (D.vertex.injective h.symm)
      rw [←eq,ts];simp
  have cap := (card_le_card cover).trans (card_insert_le ..)
  rw [F.graph.card_incidenceFinset_eq_degree,card_singleton] at cap
  have low := degree_lower F.graph F.rigid x
  omega

theorem internal_count : (∑ i,D.inner i) ≤ 2 := by
  classical
  let f (z : (i : D.links) × Fin (D.inner i)) := D.vertex (.inr z)
  let u := e.val.out
  let t : Finset (Fin F.n) := {u.1,u.2}
  have all (z : (i : D.links) × Fin (D.inner i)) : f z∈t := by
    have hz := D.internal_on_removed z.1 z.2
    rw [←show s(u.1,u.2)=e.val from e.val.out_eq] at hz
    simpa only [t,f,mem_insert,mem_singleton,Sym2.mem_iff] using hz
  let ins (z : (i : D.links) × Fin (D.inner i)) : ↥t := ⟨f z,all z⟩
  have count := Fintype.card_le_of_injective ins (fun i j h =>
    Sum.inr.inj (D.vertex.injective (congrArg Subtype.val h)))
  rw [Fintype.card_sigma,Fintype.card_coe] at count
  simp only [Fintype.card_fin] at count
  exact count.trans ((card_insert_le ..).trans (by simp))

theorem link_count : Fintype.card D.links ≤ Fintype.card D.core.Edge+2 := by
  classical
  let short := univ.filter (fun i => D.inner i=0)
  have a : short.card ≤ Fintype.card D.core.Edge := by
    apply card_le_card_of_injOn D.tag (fun _ _ => mem_univ _)
    intro i hi j hj
    exact D.short_injective (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have b : (univ \ short).card ≤ ∑ i,D.inner i := by
    calc _ = ∑ _i ∈ univ \ short,1 := by simp
         _ ≤ ∑ i ∈ univ \ short,D.inner i := by
            apply sum_le_sum
            intro i hi
            have nz := (mem_sdiff.mp hi).2
            simp [short] at nz
            omega
         _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have sz := card_sdiff_add_card_eq_card (subset_univ short)
  rw [card_univ] at sz
  have two := D.internal_count
  omega

theorem rank_drop : sizeRank F.graph ≤ sizeRank D.core.graph+3 := by
  classical
  have same := Fintype.card_congr D.edge
  have verts := Fintype.card_congr D.vertex
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at verts
  simp only [Fintype.card_fin] at verts
  rw [Fintype.card_sigma] at same
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at same
  have cnt (K : Skeleton) : Fintype.card K.Edge = K.graph.edgeFinset.card := K.graph.edgeFinset_card.symm
  have diff : Fintype.card (eraseEdge F.graph e).edgeSet + 1 = F.graph.edgeFinset.card := by
    rw [←SimpleGraph.edgeFinset_card]
    have eq : (eraseEdge F.graph e).edgeFinset = F.graph.edgeFinset.erase e.val := by
      ext w;simp only [mem_edgeFinset,edge_survives,mem_erase];tauto
    rw [eq];exact card_erase_add_one (F.graph.mem_edgeFinset.mpr e.property)
  have link := D.link_count
  rw [cnt] at link
  unfold sizeRank
  simp only [Fintype.card_fin] at *
  omega

end SmoothedDeletion
end DistinctCycleLengths.RigidApex
