module
public import DistinctCycleLengths.V2KernelGroup5755_00
public import DistinctCycleLengths.V2KernelGroup5755_01
public import DistinctCycleLengths.V2KernelGroup5755_02
public import DistinctCycleLengths.V2KernelGroup5755_03
public import DistinctCycleLengths.V2KernelGroup5755_04
public import DistinctCycleLengths.V2KernelGroup5755_05
public import DistinctCycleLengths.V2KernelGroup5755_06
public import DistinctCycleLengths.V2KernelGroup5755_07
public import DistinctCycleLengths.V2KernelGroup5755_08
public import DistinctCycleLengths.V2KernelGroup5755_09
public import DistinctCycleLengths.V2KernelGroup5755_10
public import DistinctCycleLengths.V2KernelGroup5755_11
public import DistinctCycleLengths.V2KernelGroup5755_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5755 : List (KRow 18 11) := ks5755_0 ++ ks5755_1 ++ ks5755_2 ++ ks5755_3 ++ ks5755_4 ++ ks5755_5 ++ ks5755_6 ++ ks5755_7 ++ ks5755_8 ++ ks5755_9 ++ ks5755_10 ++ ks5755_11 ++ ks5755_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5755_paid : Coverage g5755 stateMass kernelPaying := by
  apply batched_payment g5755 lookup lookup_valid rows5755
  · simp [rows5755,ks5755_0_valid,ks5755_1_valid,ks5755_2_valid,ks5755_3_valid,ks5755_4_valid,ks5755_5_valid,ks5755_6_valid,ks5755_7_valid,ks5755_8_valid,ks5755_9_valid,ks5755_10_valid,ks5755_11_valid,ks5755_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5755,listLoad_append,ks5755_0_loads,ks5755_1_loads,ks5755_2_loads,ks5755_3_loads,ks5755_4_loads,ks5755_5_loads,ks5755_6_loads,ks5755_7_loads,ks5755_8_loads,ks5755_9_loads,ks5755_10_loads,ks5755_11_loads,ks5755_12_loads]
    decide +kernel
  · simp only [rows5755,listHeight_append,ks5755_0_heights,ks5755_1_heights,ks5755_2_heights,ks5755_3_heights,ks5755_4_heights,ks5755_5_heights,ks5755_6_heights,ks5755_7_heights,ks5755_8_heights,ks5755_9_heights,ks5755_10_heights,ks5755_11_heights,ks5755_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
