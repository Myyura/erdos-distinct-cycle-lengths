module
public import DistinctCycleLengths.V2KernelGroup5571_00
public import DistinctCycleLengths.V2KernelGroup5571_01
public import DistinctCycleLengths.V2KernelGroup5571_02
public import DistinctCycleLengths.V2KernelGroup5571_03
public import DistinctCycleLengths.V2KernelGroup5571_04
public import DistinctCycleLengths.V2KernelGroup5571_05
public import DistinctCycleLengths.V2KernelGroup5571_06
public import DistinctCycleLengths.V2KernelGroup5571_07
public import DistinctCycleLengths.V2KernelGroup5571_08
public import DistinctCycleLengths.V2KernelGroup5571_09
public import DistinctCycleLengths.V2KernelGroup5571_10
public import DistinctCycleLengths.V2KernelGroup5571_11

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5571 : List (KRow 18 11) := ks5571_0 ++ ks5571_1 ++ ks5571_2 ++ ks5571_3 ++ ks5571_4 ++ ks5571_5 ++ ks5571_6 ++ ks5571_7 ++ ks5571_8 ++ ks5571_9 ++ ks5571_10 ++ ks5571_11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5571_paid : Coverage g5571 stateMass kernelPaying := by
  apply batched_payment g5571 lookup lookup_valid rows5571
  · simp [rows5571,ks5571_0_valid,ks5571_1_valid,ks5571_2_valid,ks5571_3_valid,ks5571_4_valid,ks5571_5_valid,ks5571_6_valid,ks5571_7_valid,ks5571_8_valid,ks5571_9_valid,ks5571_10_valid,ks5571_11_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5571,listLoad_append,ks5571_0_loads,ks5571_1_loads,ks5571_2_loads,ks5571_3_loads,ks5571_4_loads,ks5571_5_loads,ks5571_6_loads,ks5571_7_loads,ks5571_8_loads,ks5571_9_loads,ks5571_10_loads,ks5571_11_loads]
    decide +kernel
  · simp only [rows5571,listHeight_append,ks5571_0_heights,ks5571_1_heights,ks5571_2_heights,ks5571_3_heights,ks5571_4_heights,ks5571_5_heights,ks5571_6_heights,ks5571_7_heights,ks5571_8_heights,ks5571_9_heights,ks5571_10_heights,ks5571_11_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
