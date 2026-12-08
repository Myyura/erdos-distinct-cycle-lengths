module
public import DistinctCycleLengths.V2KernelGroup5712_00
public import DistinctCycleLengths.V2KernelGroup5712_01
public import DistinctCycleLengths.V2KernelGroup5712_02
public import DistinctCycleLengths.V2KernelGroup5712_03
public import DistinctCycleLengths.V2KernelGroup5712_04
public import DistinctCycleLengths.V2KernelGroup5712_05
public import DistinctCycleLengths.V2KernelGroup5712_06
public import DistinctCycleLengths.V2KernelGroup5712_07
public import DistinctCycleLengths.V2KernelGroup5712_08
public import DistinctCycleLengths.V2KernelGroup5712_09
public import DistinctCycleLengths.V2KernelGroup5712_10
public import DistinctCycleLengths.V2KernelGroup5712_11
public import DistinctCycleLengths.V2KernelGroup5712_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5712 : List (KRow 18 11) := ks5712_0 ++ ks5712_1 ++ ks5712_2 ++ ks5712_3 ++ ks5712_4 ++ ks5712_5 ++ ks5712_6 ++ ks5712_7 ++ ks5712_8 ++ ks5712_9 ++ ks5712_10 ++ ks5712_11 ++ ks5712_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5712_paid : Coverage g5712 stateMass kernelPaying := by
  apply batched_payment g5712 lookup lookup_valid rows5712
  · simp [rows5712,ks5712_0_valid,ks5712_1_valid,ks5712_2_valid,ks5712_3_valid,ks5712_4_valid,ks5712_5_valid,ks5712_6_valid,ks5712_7_valid,ks5712_8_valid,ks5712_9_valid,ks5712_10_valid,ks5712_11_valid,ks5712_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5712,listLoad_append,ks5712_0_loads,ks5712_1_loads,ks5712_2_loads,ks5712_3_loads,ks5712_4_loads,ks5712_5_loads,ks5712_6_loads,ks5712_7_loads,ks5712_8_loads,ks5712_9_loads,ks5712_10_loads,ks5712_11_loads,ks5712_12_loads]
    decide +kernel
  · simp only [rows5712,listHeight_append,ks5712_0_heights,ks5712_1_heights,ks5712_2_heights,ks5712_3_heights,ks5712_4_heights,ks5712_5_heights,ks5712_6_heights,ks5712_7_heights,ks5712_8_heights,ks5712_9_heights,ks5712_10_heights,ks5712_11_heights,ks5712_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
