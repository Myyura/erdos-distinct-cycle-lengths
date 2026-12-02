module
public import DistinctCycleLengths.StructureSimpleCenter
public import DistinctCycleLengths.StructureBundleCut
public import DistinctCycleLengths.NetworkCentroid

/-! Rigid-edge counts and Euler rank in the coordinates of the actual
rim-and-spokes skeleton. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph RigidApex TwoTrees Mesh Mesh.Subdivision
open scoped Classical

theorem cycle_count_map {E F V X : Type*} [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq X]
    (g : E → V × V) (h : F → X × X) (i : E ↪ F) (v : V ↪ X)
    (ends : ∀ e,SameEnds (onEnds v (g e)) (h (i e))) :
    (allCycles g).card ≤ (allCycles h).card ∧
    ∀ e f,(cyclePairs g e f).card ≤ (cyclePairs h (i e) (i f)).card := by
  have countMap (A : Finset (Finset E)) (B : Finset (Finset F))
      (inc : ∀ s ∈ A,s.map i ∈ B) : A.card ≤ B.card := by
    have h := card_le_card (show A.image (Finset.map i) ⊆ B from by
      intro y hy; obtain ⟨s,hs,rfl⟩ := mem_image.mp hy; exact inc s hs)
    rwa [card_image_of_injective _ (Finset.map_injective i)] at h
  constructor
  · apply countMap
    exact fun s hs => mem_filter.mpr ⟨mem_univ _,cycle_embedding _ _ i v ends (mem_filter.mp hs).2⟩
  · intro e f
    apply countMap
    intro s hs
    obtain ⟨cycle,a,b⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _,cycle_embedding _ _ i v ends cycle,
      mem_map_of_mem _ a,mem_map_of_mem _ b⟩

variable (F : Skeleton) (v : Fin F.n)
abbrev rim := skeleton (Deleted F.graph v) (apexSite F.graph v)

theorem rim_counts_from_pairs (H : ApexInputs) :
    (∀ e f : ApexLabels F.graph v,e≠f → apexNumber F.graph ≤ (cyclePairs (rim F v) e f).card) ∧
    apexNumber F.graph*(sizeRank F.graph)^2 ≤ 4000*(allCycles (rim F v)).card := by
  classical
  let i := Equiv.ofBijective _ (labels_bijective F.graph v)
  let j := vertexLabel v
  have compatible (a : F.Edge) : SameEnds (onEnds j.symm (ends F.graph a)) ((rim F v) (i.symm a)) := by
    let z := i.symm a
    have h := skeleton_incidence F.graph v z
    have ident : originalEdge F.graph v z = a := i.apply_symm_apply a
    rw [ident] at h
    have pair : s((ends F.graph a).1,(ends F.graph a).2) = a.val := a.val.out_eq
    have eq := congrArg (Sym2.map j.symm) (pair.trans h.symm)
    apply Sym2.mk_eq_mk_iff.mp
    simpa [rim,onEnds,j,z] using eq
  obtain ⟨all,both⟩ := cycle_count_map _ _ i.symm.toEmbedding j.symm.toEmbedding compatible
  obtain ⟨pairs,_,qty⟩ := rigid_count_from_pairs H F
  refine ⟨?_,qty.trans (Nat.mul_le_mul_left 4000 all)⟩
  intro e f ne
  have bound := (pairs (i e) (i f) (i.injective.ne ne)).trans (both (i e) (i f))
  simpa using bound

theorem rim_counts (H : DeletionInputs) :
    (∀ e f : ApexLabels F.graph v,e≠f → apexNumber F.graph ≤ (cyclePairs (rim F v) e f).card) ∧
    apexNumber F.graph*(sizeRank F.graph)^2 ≤ 4000*(allCycles (rim F v)).card :=
  rim_counts_from_pairs F v H.apexInputs

theorem rim_rank : labelledRank (rim F v) = (sizeRank F.graph : ℤ) := by
  have es := Fintype.card_congr (Equiv.ofBijective _ (labels_bijective F.graph v))
  have vs := Fintype.card_congr (vertexLabel v)
  rw [←rank_eq_cast F.graph F.rigid]
  unfold labelledRank RigidApex.rank
  rw [es,vs,F.graph.edgeFinset_card]

theorem rim_apex (max : F.graph.degree v=RigidApex.maxDegree F.graph) :
    RigidApex.rank (Deleted F.graph v) = (apexNumber F.graph : ℤ) := by
  obtain ⟨_,le,_⟩ := max_degree_data F.graph F.rigid
  rw [show RigidApex.rank (Deleted F.graph v) = _ from rank_delete F.graph v,rank_eq_cast F.graph F.rigid,max]
  unfold apexNumber; omega

theorem output_cycle_count {A X : Type*} [Fintype A] [DecidableEq X] {m n : ℕ}
    {g : A → X × X} {G : Edges m n} (L : EndpointIso g G) : (allCycles g).card ≤ (cycles G).card := by
  have h := (cycle_count_map g G L.edge.toEmbedding L.vertex.toEmbedding (fun e => Or.inl (L.incidence e))).1
  have eq : allCycles G = cycles G := by
    ext s
    simp only [allCycles,mem_filter,mem_univ,true_and,mem_cycles_iff]
  exact eq ▸ h

end DistinctCycleLengths.Structure
