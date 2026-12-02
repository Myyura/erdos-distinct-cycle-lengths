module
public import DistinctCycleLengths.StructureTransferEmbedding
public import DistinctCycleLengths.RigidReduction

/-! The labelled spine left by the rigid apex reduction is a tree.
Each spoke edge is retained with its original label and no label on
an omitted edge occurs. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset Mesh Mesh.Subdivision Mesh.EarCount SimpleGraph TwoTrees Structure
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem tree_of_whole_size {A V : Type*} [Fintype A] [Fintype V] (g : A→V×V)
    (whole : Whole g) (size : Fintype.card A+1=Fintype.card V) : Forest g := by
  let a := Fintype.equivFin A
  let v := Fintype.equivFin V
  let t := labelled a v g
  let e : EndpointIso g t := ⟨a,v,fun i => (labelled_apply a v g i).symm⟩
  have f : Forest t := forest_of_independent t (MetricTrees.tree_independent t
    ((MetricTrees.mem_trees t).mpr ⟨by simpa [MetricTrees.spans,Whole] using e.whole whole,by simpa using size⟩))
  intro L R same
  apply Finset.map_injective e.edge.toEmbedding
  apply f
  intro col
  rw [show moment t (L.map e.edge.toEmbedding) col=_ from e.embedding.moment_map L col,
    show moment t (R.map e.edge.toEmbedding) col=_ from e.embedding.moment_map R col]
  exact same _

theorem subdivided_spine {V : Type*} [Fintype V] (T : SimpleGraph V) (ht : T.IsTree) (d : T.edgeSet→ℕ) :
    Whole (segments (ends T) d) ∧ Forest (segments (ends T) d) ∧
      Fintype.card (Seg d)+1=Fintype.card (Node V d) := by
  have con : Whole (segments (ends T) d) := full_subdivision _ _ (whole_ends T ht.connected)
  have tc := ht.card_edgeFinset
  rw [T.edgeFinset_card] at tc
  have size : Fintype.card (Seg d)+1=Fintype.card (Node V d) := by
    simp [Seg,Node,Fintype.card_sigma,sum_add_distrib]
    simp at tc
    omega
  exact ⟨con,tree_of_whole_size _ con size,size⟩

variable {V I : Type*} {Y T : SimpleGraph V} (sub : T≤Y)
variable {B W : Labels Y I→Type*} (N : (j : Labels Y I)→B j→External (W j)×External (W j))
variable {d : T.edgeSet→ℕ} (p : ∀e,ChosenPath (N (treeLabel sub e)) (d e))

theorem retained_spoke (i : I) (b : B (.inr i)) : keepEdges sub N p (.inr ⟨i,b⟩)=⟨.inr i,b⟩ := rfl

theorem omitted_base (e : Y.edgeSet) (omitted : e.val∉T.edgeSet) :
    ∀a,(keepEdges sub N p a).1≠.inl e := by
  rintro (⟨j,l⟩|⟨i,b⟩) eq
  · have h : (⟨j.val,edgeSet_mono sub j.property⟩ : Y.edgeSet)=e := Sum.inl.inj eq
    exact omitted (congrArg Subtype.val h ▸ j.property)
  · exact Sum.inr_ne_inl eq

end DistinctCycleLengths.RigidApex
