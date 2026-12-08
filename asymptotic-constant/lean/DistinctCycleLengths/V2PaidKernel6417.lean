module
public import DistinctCycleLengths.V2KernelGroup6417_00
public import DistinctCycleLengths.V2KernelGroup6417_01
public import DistinctCycleLengths.V2KernelGroup6417_02
public import DistinctCycleLengths.V2KernelGroup6417_03
public import DistinctCycleLengths.V2KernelGroup6417_04
public import DistinctCycleLengths.V2KernelGroup6417_05
public import DistinctCycleLengths.V2KernelGroup6417_06
public import DistinctCycleLengths.V2KernelGroup6417_07
public import DistinctCycleLengths.V2KernelGroup6417_08
public import DistinctCycleLengths.V2KernelGroup6417_09
public import DistinctCycleLengths.V2KernelGroup6417_10
public import DistinctCycleLengths.V2KernelGroup6417_11
public import DistinctCycleLengths.V2KernelGroup6417_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows6417 : List (KRow 18 11) := ks6417_0 ++ ks6417_1 ++ ks6417_2 ++ ks6417_3 ++ ks6417_4 ++ ks6417_5 ++ ks6417_6 ++ ks6417_7 ++ ks6417_8 ++ ks6417_9 ++ ks6417_10 ++ ks6417_11 ++ ks6417_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph6417_paid : Coverage g6417 stateMass kernelPaying := by
  apply batched_payment g6417 lookup lookup_valid rows6417
  · simp [rows6417,ks6417_0_valid,ks6417_1_valid,ks6417_2_valid,ks6417_3_valid,ks6417_4_valid,ks6417_5_valid,ks6417_6_valid,ks6417_7_valid,ks6417_8_valid,ks6417_9_valid,ks6417_10_valid,ks6417_11_valid,ks6417_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows6417,listLoad_append,ks6417_0_loads,ks6417_1_loads,ks6417_2_loads,ks6417_3_loads,ks6417_4_loads,ks6417_5_loads,ks6417_6_loads,ks6417_7_loads,ks6417_8_loads,ks6417_9_loads,ks6417_10_loads,ks6417_11_loads,ks6417_12_loads]
    decide +kernel
  · simp only [rows6417,listHeight_append,ks6417_0_heights,ks6417_1_heights,ks6417_2_heights,ks6417_3_heights,ks6417_4_heights,ks6417_5_heights,ks6417_6_heights,ks6417_7_heights,ks6417_8_heights,ks6417_9_heights,ks6417_10_heights,ks6417_11_heights,ks6417_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
