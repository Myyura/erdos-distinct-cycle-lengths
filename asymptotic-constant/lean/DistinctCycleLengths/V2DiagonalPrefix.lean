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
public import DistinctCycleLengths.V2DiagonalPaid0017
public import DistinctCycleLengths.V2DiagonalPaid0018
public import DistinctCycleLengths.V2DiagonalPaid0019
public import DistinctCycleLengths.V2DiagonalPaid0020
public import DistinctCycleLengths.V2DiagonalPaid0021
public import DistinctCycleLengths.V2DiagonalPaid0022
public import DistinctCycleLengths.V2DiagonalPaid0023
public import DistinctCycleLengths.V2DiagonalPaid0024
public import DistinctCycleLengths.V2DiagonalPaid0025
public import DistinctCycleLengths.V2DiagonalPaid0026
public import DistinctCycleLengths.V2DiagonalPaid0027
public import DistinctCycleLengths.V2DiagonalPaid0028
public import DistinctCycleLengths.V2DiagonalPaid0029
public import DistinctCycleLengths.V2DiagonalPaid0030
public import DistinctCycleLengths.V2DiagonalPaid0031
public import DistinctCycleLengths.V2DiagonalPaid0032
public import DistinctCycleLengths.V2DiagonalPaid0033
public import DistinctCycleLengths.V2DiagonalPaid0034
public import DistinctCycleLengths.V2DiagonalPaid0035
public import DistinctCycleLengths.V2DiagonalPaid0036
public import DistinctCycleLengths.V2DiagonalPaid0037
public import DistinctCycleLengths.V2DiagonalPaid0038
public import DistinctCycleLengths.V2DiagonalPaid0039
public import DistinctCycleLengths.V2DiagonalPaid0040
public import DistinctCycleLengths.V2DiagonalPaid0041
public import DistinctCycleLengths.V2DiagonalPaid0042
public import DistinctCycleLengths.V2DiagonalPaid0043
public import DistinctCycleLengths.V2DiagonalPaid0044
public import DistinctCycleLengths.V2DiagonalPaid0045
public import DistinctCycleLengths.V2DiagonalPaid0046
public import DistinctCycleLengths.V2DiagonalPaid0047
public import DistinctCycleLengths.V2DiagonalPaid0048
public import DistinctCycleLengths.V2DiagonalPaid0049
public import DistinctCycleLengths.V2DiagonalPaid0050
public import DistinctCycleLengths.V2DiagonalPaid0051
public import DistinctCycleLengths.V2DiagonalPaid0052
public import DistinctCycleLengths.V2DiagonalPaid0053
public import DistinctCycleLengths.V2DiagonalPaid0054
public import DistinctCycleLengths.V2DiagonalPaid0055
public import DistinctCycleLengths.V2DiagonalPaid0056
public import DistinctCycleLengths.V2DiagonalPaid0057
public import DistinctCycleLengths.V2DiagonalPaid0058
public import DistinctCycleLengths.V2DiagonalPaid0059

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def diagonalCheckedCount : ℕ := 53

theorem diagonalPrefixPaid (j : Fin 8000) (small : j.val < diagonalCheckedCount) :
    (diagonalDiagram j).paid := by
  have initial (k : Fin 53) : (diagonalDiagram ⟨k.val, by omega⟩).paid := by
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
    · exact diagonalPaid17
    · exact diagonalPaid18
    · exact diagonalPaid19
    · exact diagonalPaid20
    · exact diagonalPaid21
    · exact diagonalPaid22
    · exact diagonalPaid23
    · exact diagonalPaid24
    · exact diagonalPaid25
    · exact diagonalPaid26
    · exact diagonalPaid27
    · exact diagonalPaid28
    · exact diagonalPaid29
    · exact diagonalPaid30
    · exact diagonalPaid31
    · exact diagonalPaid32
    · exact diagonalPaid33
    · exact diagonalPaid34
    · exact diagonalPaid35
    · exact diagonalPaid36
    · exact diagonalPaid37
    · exact diagonalPaid38
    · exact diagonalPaid39
    · exact diagonalPaid40
    · exact diagonalPaid41
    · exact diagonalPaid42
    · exact diagonalPaid43
    · exact diagonalPaid44
    · exact diagonalPaid45
    · exact diagonalPaid46
    · exact diagonalPaid47
    · exact diagonalPaid48
    · exact diagonalPaid49
    · exact diagonalPaid50
    · exact diagonalPaid51
    · exact diagonalPaid52
    · exact diagonalPaid53
    · exact diagonalPaid54
    · exact diagonalPaid55
    · exact diagonalPaid56
    · exact diagonalPaid57
    · exact diagonalPaid58
    · exact diagonalPaid59
  exact initial ⟨j.val,small⟩

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
