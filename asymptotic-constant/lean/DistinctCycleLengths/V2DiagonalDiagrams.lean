module
public import DistinctCycleLengths.V2KernelCatalogueReduction
public import DistinctCycleLengths.V2DiagonalDiagramData

/-! Decode the physical vertex and edge numbers in each of the 8,000
diagonal graphs. The record preserves the order of the archived edges. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels

def diagonalDigit (i : Fin 8000) (j : ℕ) : ℕ :=
  let block := diagonalBlocks[i.val / 100]'(by omega)
  let code := (block.toUTF8[49 * (i.val % 100) + j]?.getD 48).toNat
  if code ≤ 57 then code - 48 else code - 87

def diagonalArchiveIndex (i : Fin 8000) : ℕ :=
  4096 * diagonalDigit i 0 + 256 * diagonalDigit i 1 + 16 * diagonalDigit i 2 + diagonalDigit i 3

def diagonalDiagram (i : Fin 8000) : KernelDiagram :=
  let order := diagonalDigit i 4 + 1
  let size := 16 * diagonalDigit i 5 + diagonalDigit i 6
  let vertex (k : ℕ) : Fin order := ⟨diagonalDigit i k % order, Nat.mod_lt _ (Nat.succ_pos _)⟩
  ⟨size,order,fun edge => (vertex (7 + 2 * edge.val), vertex (8 + 2 * edge.val))⟩

end DistinctCycleLengths.V2.TwoState.Hull.Kernels
