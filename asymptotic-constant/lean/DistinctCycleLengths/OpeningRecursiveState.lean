module
public import DistinctCycleLengths.OpeningLocalFees
public import DistinctCycleLengths.StructureSpinePieces

/-! The recursive reconstruction of a subtree returns closed station
trees and one two-terminal piece, which may be empty. All pieces share
the original source edge labels and node owners. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ)

structure Pieces (x : V) where
  rows : Type
  [rowCount : Fintype rows]
  spine : Option rows→StationSpine (P:=V)
  filled : ∀j,Nonempty (spine (some j)).I
  closed : ∀j,CycleTransfer ((spine (some j)).asNetwork Q.nets) (Q.nets x).graph
  live : OpenTransfer ((spine none).asNetwork Q.nets) (.inl false) (.inl true) (Q.nets x).graph (.inl false) (.inl true)
attribute [instance] Pieces.rowCount

variable {Q} {x : V}
namespace Pieces
variable (p : Pieces Q x)
abbrev Slot := (j : Option p.rows) × (p.spine j).I
abbrev Edge (j : Option p.rows) := OutE (p.spine j).A ((p.spine j).privateEdges Q.nets)
def owner (a : p.Slot) := (p.spine a.1).owner a.2
def circuit : (j : Option p.rows)→CycleTransfer ((p.spine j).asNetwork Q.nets) (Q.nets x).graph
  | none => p.live.close
  | some j => p.closed j
def credit := (∑j,((p.spine (some j)).credit Q.nets-1))+(p.spine none).credit Q.nets
end Pieces

variable (Q)
structure State (U scale : ℕ) (x : V) extends Pieces Q x where
  separate : ∀i j,i≠j → ∀a b,Disjoint ((toPieces.circuit i).group a) ((toPieces.circuit j).group b)
  injection : Function.Injective toPieces.owner
  desc : ∀a,Below ρ x (toPieces.owner a)
  permitted : ∀a,eligible Q (toPieces.owner a)
  small : ∀a,(Q.nets (toPieces.owner a)).rank≤U^2
  bound : (Q.nets x).rank+1≤toPieces.credit+scale*(∑y∈below (ρ:=ρ) x,localFee Q U y)

variable {Q}
def singlePieces (x : V) : Pieces Q x where
  rows := PEmpty
  spine
    | none => StationSpine.initial x
    | some z => nomatch z
  filled z := nomatch z
  closed z := nomatch z
  live := StationSpine.initialTransfer Q.nets x

def State.stop (U scale : ℕ) (x : V) (allowed : eligible Q x) (size : (Q.nets x).rank≤U^2) :
    State Q U scale x := by
  let P := singlePieces (Q:=Q) x
  have cell (z : P.Slot) : z=⟨none,()⟩ := by rcases z with ⟨_|j,k⟩; cases k; rfl; exact nomatch j
  have own (z : P.Slot) : P.owner z=x := by rw [cell z]; rfl
  refine ⟨P,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|i) (_|j) neq
    · contradiction
    · exact nomatch j
    · exact nomatch i
    · exact nomatch i
  · exact fun a b _ => (cell a).trans (cell b).symm
  · intro a; rw [own]; exact .self
  · intro a; rw [own]; exact allowed
  · intro a; rw [own]; exact size
  · have credit : P.credit=(Q.nets x).rank+1 := by simp [P,Pieces.credit,singlePieces,StationSpine.credit,StationSpine.initial]
    rw [credit]
    omega

end DistinctCycleLengths.Structure.NetworkRecursion
end
