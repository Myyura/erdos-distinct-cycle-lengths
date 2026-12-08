module
public import DistinctCycleLengths.V2KernelGroup5545_00
public import DistinctCycleLengths.V2KernelGroup5545_01
public import DistinctCycleLengths.V2KernelGroup5545_02
public import DistinctCycleLengths.V2KernelGroup5545_03
public import DistinctCycleLengths.V2KernelGroup5545_04
public import DistinctCycleLengths.V2KernelGroup5545_05
public import DistinctCycleLengths.V2KernelGroup5545_06
public import DistinctCycleLengths.V2KernelGroup5545_07
public import DistinctCycleLengths.V2KernelGroup5545_08
public import DistinctCycleLengths.V2KernelGroup5545_09
public import DistinctCycleLengths.V2KernelGroup5545_10
public import DistinctCycleLengths.V2KernelGroup5545_11
public import DistinctCycleLengths.V2KernelGroup5545_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5545 : List (KRow 18 11) := ks5545_0 ++ ks5545_1 ++ ks5545_2 ++ ks5545_3 ++ ks5545_4 ++ ks5545_5 ++ ks5545_6 ++ ks5545_7 ++ ks5545_8 ++ ks5545_9 ++ ks5545_10 ++ ks5545_11 ++ ks5545_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5545_paid : Coverage g5545 stateMass kernelPaying := by
  apply batched_payment g5545 lookup lookup_valid rows5545
  · simp [rows5545,ks5545_0_valid,ks5545_1_valid,ks5545_2_valid,ks5545_3_valid,ks5545_4_valid,ks5545_5_valid,ks5545_6_valid,ks5545_7_valid,ks5545_8_valid,ks5545_9_valid,ks5545_10_valid,ks5545_11_valid,ks5545_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5545,listLoad_append,ks5545_0_loads,ks5545_1_loads,ks5545_2_loads,ks5545_3_loads,ks5545_4_loads,ks5545_5_loads,ks5545_6_loads,ks5545_7_loads,ks5545_8_loads,ks5545_9_loads,ks5545_10_loads,ks5545_11_loads,ks5545_12_loads]
    decide +kernel
  · simp only [rows5545,listHeight_append,ks5545_0_heights,ks5545_1_heights,ks5545_2_heights,ks5545_3_heights,ks5545_4_heights,ks5545_5_heights,ks5545_6_heights,ks5545_7_heights,ks5545_8_heights,ks5545_9_heights,ks5545_10_heights,ks5545_11_heights,ks5545_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
