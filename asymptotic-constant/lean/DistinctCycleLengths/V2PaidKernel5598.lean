module
public import DistinctCycleLengths.V2KernelGroup5598_00
public import DistinctCycleLengths.V2KernelGroup5598_01
public import DistinctCycleLengths.V2KernelGroup5598_02
public import DistinctCycleLengths.V2KernelGroup5598_03
public import DistinctCycleLengths.V2KernelGroup5598_04
public import DistinctCycleLengths.V2KernelGroup5598_05
public import DistinctCycleLengths.V2KernelGroup5598_06
public import DistinctCycleLengths.V2KernelGroup5598_07
public import DistinctCycleLengths.V2KernelGroup5598_08
public import DistinctCycleLengths.V2KernelGroup5598_09
public import DistinctCycleLengths.V2KernelGroup5598_10
public import DistinctCycleLengths.V2KernelGroup5598_11
public import DistinctCycleLengths.V2KernelGroup5598_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5598 : List (KRow 18 11) := ks5598_0 ++ ks5598_1 ++ ks5598_2 ++ ks5598_3 ++ ks5598_4 ++ ks5598_5 ++ ks5598_6 ++ ks5598_7 ++ ks5598_8 ++ ks5598_9 ++ ks5598_10 ++ ks5598_11 ++ ks5598_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5598_paid : Coverage g5598 stateMass kernelPaying := by
  apply batched_payment g5598 lookup lookup_valid rows5598
  · simp [rows5598,ks5598_0_valid,ks5598_1_valid,ks5598_2_valid,ks5598_3_valid,ks5598_4_valid,ks5598_5_valid,ks5598_6_valid,ks5598_7_valid,ks5598_8_valid,ks5598_9_valid,ks5598_10_valid,ks5598_11_valid,ks5598_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5598,listLoad_append,ks5598_0_loads,ks5598_1_loads,ks5598_2_loads,ks5598_3_loads,ks5598_4_loads,ks5598_5_loads,ks5598_6_loads,ks5598_7_loads,ks5598_8_loads,ks5598_9_loads,ks5598_10_loads,ks5598_11_loads,ks5598_12_loads]
    decide +kernel
  · simp only [rows5598,listHeight_append,ks5598_0_heights,ks5598_1_heights,ks5598_2_heights,ks5598_3_heights,ks5598_4_heights,ks5598_5_heights,ks5598_6_heights,ks5598_7_heights,ks5598_8_heights,ks5598_9_heights,ks5598_10_heights,ks5598_11_heights,ks5598_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
