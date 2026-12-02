module

public import DistinctCycleLengths.RigidNetworks

/-! An actual simple terminal path in each selected tree network embeds the
pruned network as a subgraph of the original expansion. -/

@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph
open DistinctCycleLengths.TwoTrees
open DistinctCycleLengths.Mesh.Subdivision
variable {V I : Type*} {Y T : SimpleGraph V} (sub : T ≤ Y)

def treeLabel : T.edgeSet ↪ Labels Y I :=
  by
    let f : T.edgeSet ↪ Y.edgeSet := ⟨fun e => ⟨e.val, (SimpleGraph.edgeSet_subset_edgeSet.mpr sub) e.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun e : Y.edgeSet => e.val) h)⟩
    exact f.trans ⟨Sum.inl, Sum.inl_injective⟩

def spokeLabel : I ↪ Labels Y I := ⟨Sum.inr, Sum.inr_injective⟩

def localStep {W : Type*} {d : ℕ} (inner : Fin d → W) (i : Fin (d+1)) :
    External W × External W :=
  (Fin.cases (.inl false) (fun j => .inr (inner j)) i,
    Fin.lastCases (.inl true) (fun j => .inr (inner j)) i)

def SameEnds {X : Type*} (p q : X × X) := p = q ∨ p = q.swap

/-! Each tree-network path is oriented from its false terminal to its true terminal.
Only the orientation of each labelled edge may differ from the traversal. -/
structure ChosenPath {B W : Type*} (N : B → External W × External W) (d : ℕ) where
  inner : Fin d ↪ W
  edge : Fin (d+1) ↪ B
  along : ∀ i, SameEnds (localStep inner i) (N (edge i))

variable (site : I → V) {B W : Labels Y I → Type*}
variable (N : (j : Labels Y I) → B j → External (W j) × External (W j))
variable {d : T.edgeSet → ℕ} (p : ∀ e, ChosenPath (N (treeLabel sub e)) (d e))

def treePrivate {L : Labels Y I → Type*} {K : T.edgeSet → Type*}
    (f : ∀ e, K e ↪ L (treeLabel sub e)) : Private K ↪ Private L :=
  (treeLabel sub).sigmaMap f

def spokePrivate {L : Labels Y I → Type*} : Private (Spokes Y L) ↪ Private L :=
  (spokeLabel : I ↪ Labels Y I).sigmaMap (fun _ => Function.Embedding.refl _)

def keepEdges : OutE (Seg d) (Spokes Y B) → Private B
  | .inl j => treePrivate sub (fun e => (p e).edge) j
  | .inr j => spokePrivate j

def keepVertices : OutV (Node V d) (Spokes Y W) → (Option V ⊕ Private W)
  | .inl none => .inl none
  | .inl (some (.inl v)) => .inl (some v)
  | .inl (some (.inr x)) => .inr (treePrivate sub (fun e => (p e).inner) x)
  | .inr j => .inr (spokePrivate j)

theorem keepEdges_injective : Function.Injective (keepEdges sub N p) := by
  rintro (e|e) (f|f) h
  · exact congrArg Sum.inl ((treePrivate sub _).injective h)
  · exact nomatch congrArg Sigma.fst h
  · exact nomatch congrArg Sigma.fst h
  · exact congrArg Sum.inr (spokePrivate.injective h)

theorem keepVertices_injective : Function.Injective (keepVertices sub N p) := by
  rintro ((_ | (v | x)) | j) ((_ | (w | y)) | k) h <;>
    simp only [keepVertices, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq,
      reduceCtorEq] at h ⊢
  all_goals first | assumption | exact (treePrivate sub _).injective h |
    exact spokePrivate.injective h | exact False.elim h | exact nomatch congrArg Sigma.fst h

private theorem tree_step (e : T.edgeSet) (i : Fin (d e+1)) :
    onEnds (keepVertices sub N p) (pruned Y T site N d (.inl ⟨e,i⟩)) =
      onEnds (port (skeleton Y site) (treeLabel sub e)) (localStep (p e).inner i) := by
  apply Prod.ext
  · cases i using Fin.cases <;> rfl
  · cases i using Fin.lastCases <;> simp only [pruned,collapsed,onEnds,segments,localStep,
      Fin.lastCases_last,Fin.lastCases_castSucc] <;> rfl

private theorem spoke_port (i : I) (q : External (W (.inr i))) :
    keepVertices sub N p (outPort (fun i => (Sum.inl (site i) : Node V d)) i q) =
      port (skeleton Y site) (.inr i) q := by
  rcases q with (_|_)|w <;> rfl

theorem keep_incidence (e : OutE (Seg d) (Spokes Y B)) :
    SameEnds (onEnds (keepVertices sub N p) (pruned Y T site N d e))
      (expand (skeleton Y site) N (keepEdges sub N p e)) := by
  rcases e with ⟨a,i⟩|⟨i,b⟩
  · rw [tree_step]
    rcases (p a).along i with eq|eq
    · left; rw [eq]; rfl
    · right; rw [eq]; rfl
  · left
    exact Prod.ext (spoke_port sub site N p i _) (spoke_port sub site N p i _)

end DistinctCycleLengths.RigidApex
