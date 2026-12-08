module
public import DistinctCycleLengths.V2KernelGroup6341_00
public import DistinctCycleLengths.V2KernelGroup6341_01
public import DistinctCycleLengths.V2KernelGroup6341_02
public import DistinctCycleLengths.V2KernelGroup6341_03
public import DistinctCycleLengths.V2KernelGroup6341_04
public import DistinctCycleLengths.V2KernelGroup6341_05
public import DistinctCycleLengths.V2KernelGroup6341_06
public import DistinctCycleLengths.V2KernelGroup6341_07
public import DistinctCycleLengths.V2KernelGroup6341_08
public import DistinctCycleLengths.V2KernelGroup6341_09
public import DistinctCycleLengths.V2KernelGroup6341_10
public import DistinctCycleLengths.V2KernelGroup6341_11
public import DistinctCycleLengths.V2KernelGroup6341_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows6341 : List (KRow 18 11) := ks6341_0 ++ ks6341_1 ++ ks6341_2 ++ ks6341_3 ++ ks6341_4 ++ ks6341_5 ++ ks6341_6 ++ ks6341_7 ++ ks6341_8 ++ ks6341_9 ++ ks6341_10 ++ ks6341_11 ++ ks6341_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph6341_paid : Coverage g6341 stateMass kernelPaying := by
  apply batched_payment g6341 lookup lookup_valid rows6341
  · simp [rows6341,ks6341_0_valid,ks6341_1_valid,ks6341_2_valid,ks6341_3_valid,ks6341_4_valid,ks6341_5_valid,ks6341_6_valid,ks6341_7_valid,ks6341_8_valid,ks6341_9_valid,ks6341_10_valid,ks6341_11_valid,ks6341_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows6341,listLoad_append,ks6341_0_loads,ks6341_1_loads,ks6341_2_loads,ks6341_3_loads,ks6341_4_loads,ks6341_5_loads,ks6341_6_loads,ks6341_7_loads,ks6341_8_loads,ks6341_9_loads,ks6341_10_loads,ks6341_11_loads,ks6341_12_loads]
    decide +kernel
  · simp only [rows6341,listHeight_append,ks6341_0_heights,ks6341_1_heights,ks6341_2_heights,ks6341_3_heights,ks6341_4_heights,ks6341_5_heights,ks6341_6_heights,ks6341_7_heights,ks6341_8_heights,ks6341_9_heights,ks6341_10_heights,ks6341_11_heights,ks6341_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
