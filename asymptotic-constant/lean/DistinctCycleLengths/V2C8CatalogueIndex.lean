module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import DistinctCycleLengths.V2C8Raw
public import DistinctCycleLengths.V2DiagonalDiagramData

@[expose] public section
namespace DistinctCycleLengths.V2C8Raw

def graphAt (i : Nat) : Nat :=
  let rows := V2.TwoState.Hull.Kernels.diagonalBlock (i/100)
  rows[i%100]'(Nat.mod_lt _ (by decide))

def Witness (g : Nat) := ∃ d xs, check g d xs = true

def Group (b : Nat) := ∀ i : Fin 25, Witness (graphAt (25*b+i.val))

end DistinctCycleLengths.V2C8Raw
