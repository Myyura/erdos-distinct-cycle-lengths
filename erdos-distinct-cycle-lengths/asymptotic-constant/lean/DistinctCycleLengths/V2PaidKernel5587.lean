module
public import DistinctCycleLengths.V2KernelGroup5587_00
public import DistinctCycleLengths.V2KernelGroup5587_01
public import DistinctCycleLengths.V2KernelGroup5587_02
public import DistinctCycleLengths.V2KernelGroup5587_03
public import DistinctCycleLengths.V2KernelGroup5587_04
public import DistinctCycleLengths.V2KernelGroup5587_05
public import DistinctCycleLengths.V2KernelGroup5587_06
public import DistinctCycleLengths.V2KernelGroup5587_07
public import DistinctCycleLengths.V2KernelGroup5587_08
public import DistinctCycleLengths.V2KernelGroup5587_09
public import DistinctCycleLengths.V2KernelGroup5587_10
public import DistinctCycleLengths.V2KernelGroup5587_11
public import DistinctCycleLengths.V2KernelGroup5587_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5587 : List (KRow 18 11) := ks5587_0 ++ ks5587_1 ++ ks5587_2 ++ ks5587_3 ++ ks5587_4 ++ ks5587_5 ++ ks5587_6 ++ ks5587_7 ++ ks5587_8 ++ ks5587_9 ++ ks5587_10 ++ ks5587_11 ++ ks5587_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5587_paid : Coverage g5587 stateMass kernelPaying := by
  apply batched_payment g5587 lookup lookup_valid rows5587
  · simp [rows5587,ks5587_0_valid,ks5587_1_valid,ks5587_2_valid,ks5587_3_valid,ks5587_4_valid,ks5587_5_valid,ks5587_6_valid,ks5587_7_valid,ks5587_8_valid,ks5587_9_valid,ks5587_10_valid,ks5587_11_valid,ks5587_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5587,listLoad_append,ks5587_0_loads,ks5587_1_loads,ks5587_2_loads,ks5587_3_loads,ks5587_4_loads,ks5587_5_loads,ks5587_6_loads,ks5587_7_loads,ks5587_8_loads,ks5587_9_loads,ks5587_10_loads,ks5587_11_loads,ks5587_12_loads]
    decide +kernel
  · simp only [rows5587,listHeight_append,ks5587_0_heights,ks5587_1_heights,ks5587_2_heights,ks5587_3_heights,ks5587_4_heights,ks5587_5_heights,ks5587_6_heights,ks5587_7_heights,ks5587_8_heights,ks5587_9_heights,ks5587_10_heights,ks5587_11_heights,ks5587_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
