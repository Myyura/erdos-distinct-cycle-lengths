module
public import DistinctCycleLengths.RigidDrawnPairs

/-! Relabelling a simple subdivision core by its actual simple edges.
The lifts to the host preserve marks on any one of their segments. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision TwoTrees
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

def Simple : Prop := Function.Injective M.label

theorem normalTag_injective (simple : M.Simple) : Function.Injective M.normalTag := by
  intro i j eq
  apply simple
  apply (Sym2.map.injective (Fintype.equivFin M.verts).injective)
  exact congrArg (fun e : M.normalCore.Edge => e.val) eq

theorem simple_of_tag_injective (inj : Function.Injective M.normalTag) : M.Simple := by
  intro i j eq
  apply inj;apply Subtype.ext
  exact congrArg (Sym2.map (Fintype.equivFin M.verts)) eq

def labelEquiv (simple : M.Simple) : M.links ≃ M.normalCore.Edge :=
  Equiv.ofBijective M.normalTag ⟨M.normalTag_injective simple,M.normalTag_surjective⟩

theorem core_cycle (simple : M.Simple) {c : Finset M.normalCore.Edge} (hc : Cycle (ends M.normalCore.graph) c) :
    Cycle M.graph (c.map (M.labelEquiv simple).symm.toEmbedding) := by
  apply cycle_embedding _ _ _ M.denormal.toEmbedding _ hc
  intro e
  let i := (M.labelEquiv simple).symm e
  have hi : M.normalTag i=e := (M.labelEquiv simple).apply_symm_apply e
  have h := M.norm_ends i
  dsimp only [normalEnds] at h
  rw [hi] at h
  exact h

theorem core_pair_bound (simple : M.Simple) (i j : M.links) :
    (cyclePairs (ends M.normalCore.graph) (M.normalTag i) (M.normalTag j)).card ≤ (cyclePairs M.graph i j).card := by
  let e := M.labelEquiv simple
  let A := cyclePairs (ends M.normalCore.graph) (M.normalTag i) (M.normalTag j)
  let map := fun c : Finset M.normalCore.Edge => c.map e.symm.toEmbedding
  have inside : A.image map ⊆ cyclePairs M.graph i j := by
    rintro c hc;obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
    simp only [A,cyclePairs,mem_filter,mem_univ,true_and] at hs ⊢
    have l : e i∈s := hs.2.1
    have r : e j∈s := hs.2.2
    refine ⟨M.core_cycle simple hs.1,?_,?_⟩
    · exact mem_map.mpr ⟨e i,l,e.symm_apply_apply i⟩
    · exact mem_map.mpr ⟨e j,r,e.symm_apply_apply j⟩
  have bound := card_le_card inside
  rw [card_image_of_injective A (Finset.map_injective _)] at bound;exact bound

def Separate (i j : M.links) := ∀ v,v∈M.label i → v∉M.label j

theorem normal_separate {i j : M.links} (apart : M.Separate i j) :
    disjointEdges M.normalCore.graph (M.normalTag i) (M.normalTag j) := by
  let e := Fintype.equivFin M.verts
  intro z he hf
  obtain ⟨v,rfl⟩ := e.surjective z
  have lev (k : M.links) : e v∈(M.normalTag k).val ↔ v∈M.label k := by
    change e v ∈ s(e (M.graph k).1,e (M.graph k).2) ↔ _
    simp [Sym2.mem_iff,e.injective.eq_iff,label]
  exact apart v ((lev i).mp he) ((lev j).mp hf)

theorem normal_complete (complete : ∀ x y,x≠y → (underlying M.graph).Adj x y) (x y : Fin M.normalCore.n)
    (ne : x≠y) : M.normalCore.graph.Adj x y :=
  complete _ _ (M.denormal.injective.ne ne)

end DistinctCycleLengths.RigidApex.LinkModel
