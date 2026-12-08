module
public import DistinctCycleLengths.V2KernelCatalogueReduction
public import DistinctCycleLengths.V2DiagonalDiagramData

/-! Decode the physical vertex and edge numbers in each of the 8,000
diagonal graphs. The record preserves the order of the archived edges. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels

def diagonalPackedRow (i : Fin 8000) : ℕ :=
  let block := diagonalBlock (i.val / 100)
  block[i.val % 100]'(Nat.mod_lt _ (by decide))

def packedDigit (row j : ℕ) : ℕ := (row >>> (4*j)) % 16

def diagonalArchiveIndex (i : Fin 8000) : ℕ :=
  let digit := packedDigit (diagonalPackedRow i)
  4096 * digit 0 + 256 * digit 1 + 16 * digit 2 + digit 3

def kernelFromPacked (row : ℕ) : KernelDiagram :=
  let digit := packedDigit row
  let order := digit 4 + 1
  let size := 16 * digit 5 + digit 6
  let vertex (k : ℕ) : Fin order := ⟨digit k % order, Nat.mod_lt _ (Nat.succ_pos _)⟩
  ⟨size,order,fun edge => (vertex (7 + 2 * edge.val), vertex (8 + 2 * edge.val))⟩

def diagonalDiagram (i : Fin 8000) := kernelFromPacked (diagonalPackedRow i)

end DistinctCycleLengths.V2.TwoState.Hull.Kernels
