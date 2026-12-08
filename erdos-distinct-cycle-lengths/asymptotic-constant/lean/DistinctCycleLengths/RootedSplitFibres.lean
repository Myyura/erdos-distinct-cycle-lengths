module
public import DistinctCycleLengths.RootedVirtual
public import DistinctCycleLengths.StructureOrientedSplit

/-! Parsing the fibre on the opposite side of a two-cut, and each
unchanged real child, while retaining their terminal assignments. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] {g : I→X×X}
variable (D : TwoSplit g) {B W : I→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
variable (M : (i : I)→B i→External (W i)×External (W i))

theorem fold_other (right : HoleRule D.rightEnds) (hg : BiconnectedOn g univ univ)
    (ok : ∀i∈D.right.edges,Nonempty (Parsed (M i) (.inl false) (.inl true))) :
    Nonempty (Parsed (D.folded M none) (.inl false) (.inl true)) := by
  let h := D.flip
  let m := fun (a : D.EdgeFiber none) => M (D.asExpansion.edge ⟨none,a⟩)
  have r : HoleRule (markedClosure D.right.ends h.port₁ h.port₂) := by
    have eq : markedClosure D.right.ends h.port₁ h.port₂=D.rightEnds := by funext e; cases e <;> rfl
    exact eq ▸ right
  obtain ⟨S⟩ := r.fill D.right.ends h.port₁ h.port₂ (fun e => m e) (h.left_whole hg)
    (fun e => ok e.val e.property)
  let A := D.asNetwork.expand m
  let C := composedIso D.networks (fun j => M (D.asExpansion.edge j)) none
  have pin (x : ↥D.right.verts) : (A.trans C).vertex (.inl x) =
      innerVertex (W:=D.InnerFiber) (U:=fun j => W (D.asExpansion.edge j)) none (.inl (D.rightPort x)) := rfl
  apply Nonempty.intro (S.transport (A.trans C) _ _)
  · exact (pin _).trans (by rw [D.ports_match.1]; rfl)
  · exact (pin _).trans (by rw [D.ports_match.2]; rfl)

theorem fold_real (e : ↥D.left.edges) (ok : Nonempty (Parsed (M e.val) (.inl false) (.inl true))) :
    Nonempty (Parsed (D.folded M (some e)) (.inl false) (.inl true)) := by
  let i := some e
  let m := fun (a : D.EdgeFiber i) => M (D.asExpansion.edge ⟨i,a⟩)
  let T (a : D.EdgeFiber i) : Parsed (m a) (.inl false) (.inl true) := ok.some
  let R := unitShape.parse T (by simp) unit_whole (by intro; simp [unitNetwork]) unit_closed
  let C := composedIso D.networks (fun j => M (D.asExpansion.edge j)) i
  exact ⟨R.transport C rfl rfl⟩

end DistinctCycleLengths.NetworkBudget
end
