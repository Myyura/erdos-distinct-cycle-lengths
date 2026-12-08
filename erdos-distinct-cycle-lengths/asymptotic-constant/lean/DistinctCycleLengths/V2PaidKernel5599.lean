module
public import DistinctCycleLengths.V2KernelGroup5599_00
public import DistinctCycleLengths.V2KernelGroup5599_01
public import DistinctCycleLengths.V2KernelGroup5599_02
public import DistinctCycleLengths.V2KernelGroup5599_03
public import DistinctCycleLengths.V2KernelGroup5599_04
public import DistinctCycleLengths.V2KernelGroup5599_05
public import DistinctCycleLengths.V2KernelGroup5599_06
public import DistinctCycleLengths.V2KernelGroup5599_07
public import DistinctCycleLengths.V2KernelGroup5599_08
public import DistinctCycleLengths.V2KernelGroup5599_09
public import DistinctCycleLengths.V2KernelGroup5599_10
public import DistinctCycleLengths.V2KernelGroup5599_11
public import DistinctCycleLengths.V2KernelGroup5599_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5599 : List (KRow 18 11) := ks5599_0 ++ ks5599_1 ++ ks5599_2 ++ ks5599_3 ++ ks5599_4 ++ ks5599_5 ++ ks5599_6 ++ ks5599_7 ++ ks5599_8 ++ ks5599_9 ++ ks5599_10 ++ ks5599_11 ++ ks5599_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5599_paid : Coverage g5599 stateMass kernelPaying := by
  apply batched_payment g5599 lookup lookup_valid rows5599
  · simp [rows5599,ks5599_0_valid,ks5599_1_valid,ks5599_2_valid,ks5599_3_valid,ks5599_4_valid,ks5599_5_valid,ks5599_6_valid,ks5599_7_valid,ks5599_8_valid,ks5599_9_valid,ks5599_10_valid,ks5599_11_valid,ks5599_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5599,listLoad_append,ks5599_0_loads,ks5599_1_loads,ks5599_2_loads,ks5599_3_loads,ks5599_4_loads,ks5599_5_loads,ks5599_6_loads,ks5599_7_loads,ks5599_8_loads,ks5599_9_loads,ks5599_10_loads,ks5599_11_loads,ks5599_12_loads]
    decide +kernel
  · simp only [rows5599,listHeight_append,ks5599_0_heights,ks5599_1_heights,ks5599_2_heights,ks5599_3_heights,ks5599_4_heights,ks5599_5_heights,ks5599_6_heights,ks5599_7_heights,ks5599_8_heights,ks5599_9_heights,ks5599_10_heights,ks5599_11_heights,ks5599_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
