module
public import DistinctCycleLengths.V2KernelGroup5725_00
public import DistinctCycleLengths.V2KernelGroup5725_01
public import DistinctCycleLengths.V2KernelGroup5725_02
public import DistinctCycleLengths.V2KernelGroup5725_03
public import DistinctCycleLengths.V2KernelGroup5725_04
public import DistinctCycleLengths.V2KernelGroup5725_05
public import DistinctCycleLengths.V2KernelGroup5725_06
public import DistinctCycleLengths.V2KernelGroup5725_07
public import DistinctCycleLengths.V2KernelGroup5725_08
public import DistinctCycleLengths.V2KernelGroup5725_09
public import DistinctCycleLengths.V2KernelGroup5725_10
public import DistinctCycleLengths.V2KernelGroup5725_11
public import DistinctCycleLengths.V2KernelGroup5725_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5725 : List (KRow 18 11) := ks5725_0 ++ ks5725_1 ++ ks5725_2 ++ ks5725_3 ++ ks5725_4 ++ ks5725_5 ++ ks5725_6 ++ ks5725_7 ++ ks5725_8 ++ ks5725_9 ++ ks5725_10 ++ ks5725_11 ++ ks5725_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5725_paid : Coverage g5725 stateMass kernelPaying := by
  apply batched_payment g5725 lookup lookup_valid rows5725
  · simp [rows5725,ks5725_0_valid,ks5725_1_valid,ks5725_2_valid,ks5725_3_valid,ks5725_4_valid,ks5725_5_valid,ks5725_6_valid,ks5725_7_valid,ks5725_8_valid,ks5725_9_valid,ks5725_10_valid,ks5725_11_valid,ks5725_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5725,listLoad_append,ks5725_0_loads,ks5725_1_loads,ks5725_2_loads,ks5725_3_loads,ks5725_4_loads,ks5725_5_loads,ks5725_6_loads,ks5725_7_loads,ks5725_8_loads,ks5725_9_loads,ks5725_10_loads,ks5725_11_loads,ks5725_12_loads]
    decide +kernel
  · simp only [rows5725,listHeight_append,ks5725_0_heights,ks5725_1_heights,ks5725_2_heights,ks5725_3_heights,ks5725_4_heights,ks5725_5_heights,ks5725_6_heights,ks5725_7_heights,ks5725_8_heights,ks5725_9_heights,ks5725_10_heights,ks5725_11_heights,ks5725_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
