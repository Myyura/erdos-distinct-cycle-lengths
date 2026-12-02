module
public import DistinctCycleLengths.StructureSeparators
public import DistinctCycleLengths.RigidCycleTransport
public import DistinctCycleLengths.TreeZeroForests
public import DistinctCycleLengths.TreeForestRank
public import DistinctCycleLengths.PaperRigidSpine

/-! The edge and metric conclusions of the balanced cut, and total
length under independently chosen zero-length contractions. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths
open Finset Mesh Mesh.Subdivision RigidApex
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Structure.Part
variable {A V : Type*} [DecidableEq V] {g : A→V×V}

theorem surviving_cycle (P : Part g) {s : Finset P.edges} (h : Cycle P.ends s) :
    let code := s.map (Function.Embedding.subtype (·∈P.edges))
    Cycle g code ∧ (∀ e∈code,e∈P.edges) ∧ ∀ (x : A→ℝ),∑ e∈code,x e=∑ e∈s,x e.val := by
  let i := Function.Embedding.subtype (·∈P.edges)
  let v := Function.Embedding.subtype (·∈P.verts)
  refine ⟨cycle_embedding _ _ i v (fun _ => Or.inl rfl) h,?_,?_⟩
  · intro e he;obtain ⟨j,_,rfl⟩ := mem_map.mp he;exact j.property
  · intro x;exact sum_map ..

theorem separate_cycle_labels (P Q : Part g) (dis : Disjoint P.edges Q.edges)
    {s : Finset P.edges} {t : Finset Q.edges} (cs : Cycle P.ends s) (ct : Cycle Q.ends t) :
    s.map (Function.Embedding.subtype (·∈P.edges))≠t.map (Function.Embedding.subtype (·∈Q.edges)) := by
  obtain ⟨j,hj⟩ := cs.1.1
  intro eq
  have hz := mem_map_of_mem (Function.Embedding.subtype (·∈P.edges)) hj
  exact disjoint_left.mp dis j.property ((Q.surviving_cycle ct).2.1 j.val (eq ▸ hz))

end Structure.Part

namespace TwoTrees
variable {A V I : Type*} {B W : I→Type*}

private theorem remaining_length {E : Type*} [Fintype E] [DecidableEq E] (Z : Finset E) (x : E→ℝ) (zero : ∀ e∈Z,x e=0) :
    (∑ e∈univ\Z,x e)=∑ e,x e := by
  apply sum_subset (subset_univ _)
  intro e _ he;exact zero e (by simpa using he)

theorem zero_contraction_total_length [Fintype A] [Fintype I] [∀i,Fintype (B i)]
    (l r : A→ℝ) (x : Private B→ℝ) (L R Z : Finset A)
    (zl : ∀e∈L,l e=0) (zr : ∀e∈R,r e=0) (zz : ∀e∈Z,l e+r e=0) :
    (∑ e∈univ\inZero L R,inLength l r x e)=
      ∑ e∈univ\treeZero Z,outLength l r x e := by
  calc
    _ = ∑ e,inLength l r x e := remaining_length (inZero L R) (inLength l r x) (by
    rintro ((e|e)|e) h
    · exact zl _ (by simpa [inZero] using h)
    · exact zr _ (by simpa [inZero] using h)
    · simp [inZero] at h)
    _ = ∑ e,outLength l r x e := total_length l r x
    _ = _ := (remaining_length (treeZero Z) (outLength l r x) (by
      rintro (e|e) h
      · exact zz _ (by simpa [treeZero] using h)
      · simp [treeZero] at h)).symm

/-- Cycle rank of a graph whose edge and vertex labels need only be finite. -/
def quotientGraphRank {E U : Type*} (G : E → U × U) :=
  Nat.card E+Nat.card (Components G)-Nat.card U

theorem zero_contraction_rank [Fintype A] [Fintype V] [Fintype I] [∀i,Fintype (B i)] [∀i,Fintype (W i)]
    (tree : A→V×V) (site : I→V) (station : (i:I)→B i→External (W i) × External (W i))
    (forest : Forest tree) (root : V) (conn : ∀ v w,(Quot.mk _ v : Components tree)=Quot.mk _ w)
    (size : Fintype.card V=Fintype.card A+1) (L R Z : Finset A) :
    quotientGraphRank (contractedGraph (original tree site station) (inZero L R)) =
      quotientGraphRank (contractedGraph (collapsed tree site station) (treeZero Z)) :=
  (contracted_rank _ _ (in_zero_forest tree site station forest L R)).trans
    ((rank_eq tree site station root conn size).trans
      (contracted_rank _ _ (out_zero_forest tree site station forest Z)).symm)

end TwoTrees
end DistinctCycleLengths
