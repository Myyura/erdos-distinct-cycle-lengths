module
public import DistinctCycleLengths.V2DiagonalPaid0007
public import DistinctCycleLengths.V2DiagonalPaid0008
public import DistinctCycleLengths.V2DiagonalPaid0009
public import DistinctCycleLengths.V2DiagonalPaid0010
public import DistinctCycleLengths.V2DiagonalPaid0011
public import DistinctCycleLengths.V2DiagonalPaid0012
public import DistinctCycleLengths.V2DiagonalPaid0013
public import DistinctCycleLengths.V2DiagonalPaid0014
public import DistinctCycleLengths.V2DiagonalPaid0015
public import DistinctCycleLengths.V2DiagonalPaid0016

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def diagonalCheckedCount : ℕ := 10

theorem diagonalPrefixPaid (j : Fin 8000) (small : j.val < diagonalCheckedCount) :
    (diagonalDiagram j).paid := by
  have initial (k : Fin 10) : (diagonalDiagram ⟨k.val, by omega⟩).paid := by
    fin_cases k
    · exact diagonalPaid7
    · exact diagonalPaid8
    · exact diagonalPaid9
    · exact diagonalPaid10
    · exact diagonalPaid11
    · exact diagonalPaid12
    · exact diagonalPaid13
    · exact diagonalPaid14
    · exact diagonalPaid15
    · exact diagonalPaid16
  exact initial ⟨j.val,small⟩

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
