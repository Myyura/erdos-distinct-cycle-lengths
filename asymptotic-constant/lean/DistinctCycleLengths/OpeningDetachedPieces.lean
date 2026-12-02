module
public import DistinctCycleLengths.OpeningFramePush
public import DistinctCycleLengths.OpeningRootOutput
public import DistinctCycleLengths.StructureLargeRigidLayout

/-! A local forest of whole stations is disjoint from the children
detached at this node. Close all remaining pieces in each such child. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh RigidApex TwoTrees NetworkBudget NetworkRoster Stations
open scoped Classical
namespace Detached
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ} (Z : Frame ρ Q.nets x)
abbrev Layout := RigidLayout Q.nets (fun i => (Z.child i).val) Z.graph (U^2)
variable (L : Layout (U:=U) Z)
variable (p : ∀i : ↥L.detached,State Q U scale (Z.child i.val).val)
abbrev Row := L.rows ⊕ ((i : ↥L.detached) × (p i).toPieces.Kept)
variable (nl : ∀i,(Z.graph i).1≠(Z.graph i).2)
def pieces : Pieces Q x where
  rows := Row Z L p
  spine
    | none => StationSpine.hole
    | some (.inl r) => L.piece r
    | some (.inr ⟨i,j⟩) => (p i).spine j.val
  filled
    | .inl r => L.filled r
    | .inr ⟨_,j⟩ => j.property
  closed
    | .inl r => pushExpanded Z (L.transfer r)
    | .inr ⟨i,j⟩ => pushChild Z i.val (nl _) ((p i).toPieces.circuit j.val)
  live := StationSpine.vacant Q.nets (Q.nets x)

abbrev Part := pieces Z L p nl

theorem emptyEdge (a : (Part Z L p nl).Edge none) : False := by
  rcases a with a|⟨j,_⟩
  · exact nomatch a
  · exact nomatch j

theorem disjoint_local_child (r : L.rows) (i : ↥L.detached) (j : (p i).toPieces.Kept) (a b) :
    Disjoint ((pushExpanded Z (L.transfer r)).group a)
      ((pushChild Z i.val (nl _) ((p i).toPieces.circuit j.val)).group b) := by
  apply disjoint_left.mpr
  intro z ha hb
  obtain ⟨z,rfl⟩ := Z.expansion.edge.surjective z
  obtain ⟨e,_,rfl⟩ := mem_map.mp ((pushChild_hit_iff ..).mp hb)
  exact L.avoids r a i.val i.property e ((pushExpanded_hit_iff ..).mp ha)

theorem disjoint_children (i k : ↥L.detached) (j : (p i).toPieces.Kept) (l : (p k).toPieces.Kept)
    (ne : (⟨i,j⟩ : (u : ↥L.detached) × (p u).toPieces.Kept)≠⟨k,l⟩) (a b) :
    Disjoint ((pushChild Z i.val (nl _) ((p i).toPieces.circuit j.val)).group a)
      ((pushChild Z k.val (nl _) ((p k).toPieces.circuit l.val)).group b) := by
  apply disjoint_left.mpr
  intro z ha hb
  obtain ⟨z,rfl⟩ := Z.expansion.edge.surjective z
  obtain ⟨e,he,eq⟩ := mem_map.mp ((pushChild_hit_iff ..).mp ha)
  obtain ⟨f,hf,eq'⟩ := mem_map.mp ((pushChild_hit_iff ..).mp hb)
  have fst : i.val=k.val := congrArg Sigma.fst (eq.trans eq'.symm)
  obtain rfl : i=k := Subtype.ext fst
  obtain rfl : e=f := (childEdge Z i.val).injective (eq.trans eq'.symm)
  have sep : j.val≠l.val := fun h => ne (congrArg (Sigma.mk i) (Subtype.ext h))
  exact disjoint_left.mp ((p i).separate _ _ sep a b) he hf

theorem separate (i j : Option (Row Z L p)) (diff : i≠j) (a : (Part Z L p nl).Edge i) (b : (Part Z L p nl).Edge j) :
    Disjoint (((Part Z L p nl).circuit i).group a) (((Part Z L p nl).circuit j).group b) := by
  rcases i with _|i
  · exact (emptyEdge Z L p nl a).elim
  rcases j with _|j
  · exact (emptyEdge Z L p nl b).elim
  rcases i with i|⟨i,r⟩ <;> rcases j with j|⟨j,t⟩
  · apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨z,rfl⟩ := Z.expansion.edge.surjective z
    exact disjoint_left.mp (L.separate i j (fun h => diff (h ▸ rfl)) a b)
      ((pushExpanded_hit_iff ..).mp ha) ((pushExpanded_hit_iff ..).mp hb)
  · exact disjoint_local_child Z L p nl i j t a b
  · exact (disjoint_local_child Z L p nl j i r b a).symm
  · exact disjoint_children Z L p nl i j r t (fun h => diff (congrArg (some ∘ Sum.inr) h)) a b

end Detached
end DistinctCycleLengths.Structure.NetworkRecursion
