module
public import DistinctCycleLengths.V2DiagonalDiagramData

/-! The order and size digits alone separate every archived diagonal
from the immediate children in the dense deletion argument. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels

def densityDigitTest (row : ℕ) : Bool :=
  decide (16*((row >>> 20)%16)+(row >>> 24)%16+1 < 3*((row >>> 16)%16))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem densityBlocksPass :
    (List.range 80).all (fun b => (diagonalBlock b).toList.all densityDigitTest) = true := by
  decide +kernel

theorem densityRowPass (b j : ℕ) (hb : b<80) (hj : j<100) :
    densityDigitTest (diagonalBlock b)[j] = true := by
  have block := List.all_eq_true.mp densityBlocksPass b (List.mem_range.mpr hb)
  exact List.all_eq_true.mp block _ (by simp only [Vector.mem_toList_iff];exact Vector.getElem_mem ..)

end DistinctCycleLengths.V2.TwoState.Hull.Kernels
