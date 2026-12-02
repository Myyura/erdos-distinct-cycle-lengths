module
public import DistinctCycleLengths.StructureRigidPiece

/-! The graph-level result of opening one marked rigid node. Surviving
spokes are still whole small children. All other positive children are
detached independently from the forest of base paths. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
variable {P : Type} {d n : ℕ}

structure RigidLayout (N : P→Network) (idx : Fin d→P) (g : Edges d n) (K : ℕ) where
  rows : Type
  [rowCount : Fintype rows]
  piece : rows→StationSpine (P:=P)
  filled : ∀j,Nonempty (piece j).I
  transfer : ∀j,CycleTransfer ((piece j).asNetwork N) (expand g (fun i => (N (idx i)).graph))
  detached : Finset (Fin d)
  separate : ∀j l,j≠l → ∀a b,Disjoint ((transfer j).group a) ((transfer l).group b)
  avoids : ∀j a i,i∈detached → ∀b,(⟨i,b⟩ : Private (fun i => Fin (N (idx i)).edgeCount))∉(transfer j).group a
  slot : ((j : rows) × (piece j).I) ↪ Fin d
  owner : ∀a,(piece a.1).owner a.2=idx (slot a)
  small : ∀a,(N (idx (slot a))).rank≤K
  slot_outside : ∀a,slot a∉detached
attribute [instance] RigidLayout.rowCount

def RigidLayout.recovered {N : P→Network} {idx : Fin d→P} {g : Edges d n} {K}
    (L : RigidLayout N idx g K) : ℕ :=
  (∑ j,((L.piece j).credit N-1)) + ∑ i∈L.detached,(N (idx i)).rank

end DistinctCycleLengths.Structure
