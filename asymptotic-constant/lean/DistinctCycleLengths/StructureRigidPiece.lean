module
public import DistinctCycleLengths.StructureRimComponents
public import DistinctCycleLengths.StructureSpinePieces

/-! Transfer an individual component of the retained rigid rim. Spine
edges expand along chosen paths and each surviving spoke keeps its whole
child network, with the original labels and orientations accounted for. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
variable {P J V : Type} [Fintype J] (N : P→Network) (S : StationSpine (P:=P))
variable {g : J→V×V} (L : EndpointEmbedding S.skeleton g) (C : J→Network)
variable (same : ∀ i,C (L.edge (.inr i))=N (S.owner i))
variable (path : (a : S.A)→Finset (Fin (C (L.edge (.inl a))).edgeCount))
variable (works : ∀a,PathSet (C (L.edge (.inl a))).graph (.inl false) (.inl true) (path a))
namespace StationSpine
def rigidChild (j : S.A⊕S.I) : OpenTransfer (S.baseNet N j) (.inl false) (.inl true)
    (C (L.edge j)).graph (.inl false) (.inl true) := by
  rcases j with a|i
  · exact pathTransfer _ (by simp) (path a) (works a)
  · rw [same i]
    exact (EndpointIso.embedding (⟨Equiv.refl _,Equiv.refl _,fun _ => rfl⟩ : EndpointIso _ (N (S.owner i)).graph)).openTransfer (.inl false) (.inl true)

def rigidPiece : CycleTransfer (S.asNetwork N) (expand g (fun j => (C j).graph)) := by
  let e := (S.networkIso N).symm.trans (S.asExpansion N)
  let start := e.embedding.openTransfer (.inl true) (.inl true)
  let a := (OpenTransfer.expand S.skeleton _ _ (S.rigidChild N L C same path works) none none)
  let b := L.expandTransfer (fun j => (C j).graph) none none
  exact ((start.trans a).trans b).close

end StationSpine
end DistinctCycleLengths.Structure
