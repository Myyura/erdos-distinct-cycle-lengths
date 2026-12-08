module
public import DistinctCycleLengths.V2KernelGroup5794_00
public import DistinctCycleLengths.V2KernelGroup5794_01
public import DistinctCycleLengths.V2KernelGroup5794_02
public import DistinctCycleLengths.V2KernelGroup5794_03
public import DistinctCycleLengths.V2KernelGroup5794_04
public import DistinctCycleLengths.V2KernelGroup5794_05
public import DistinctCycleLengths.V2KernelGroup5794_06
public import DistinctCycleLengths.V2KernelGroup5794_07
public import DistinctCycleLengths.V2KernelGroup5794_08
public import DistinctCycleLengths.V2KernelGroup5794_09
public import DistinctCycleLengths.V2KernelGroup5794_10
public import DistinctCycleLengths.V2KernelGroup5794_11

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5794 : List (KRow 18 11) := ks5794_0 ++ ks5794_1 ++ ks5794_2 ++ ks5794_3 ++ ks5794_4 ++ ks5794_5 ++ ks5794_6 ++ ks5794_7 ++ ks5794_8 ++ ks5794_9 ++ ks5794_10 ++ ks5794_11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5794_paid : Coverage g5794 stateMass kernelPaying := by
  apply batched_payment g5794 lookup lookup_valid rows5794
  · simp [rows5794,ks5794_0_valid,ks5794_1_valid,ks5794_2_valid,ks5794_3_valid,ks5794_4_valid,ks5794_5_valid,ks5794_6_valid,ks5794_7_valid,ks5794_8_valid,ks5794_9_valid,ks5794_10_valid,ks5794_11_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5794,listLoad_append,ks5794_0_loads,ks5794_1_loads,ks5794_2_loads,ks5794_3_loads,ks5794_4_loads,ks5794_5_loads,ks5794_6_loads,ks5794_7_loads,ks5794_8_loads,ks5794_9_loads,ks5794_10_loads,ks5794_11_loads]
    decide +kernel
  · simp only [rows5794,listHeight_append,ks5794_0_heights,ks5794_1_heights,ks5794_2_heights,ks5794_3_heights,ks5794_4_heights,ks5794_5_heights,ks5794_6_heights,ks5794_7_heights,ks5794_8_heights,ks5794_9_heights,ks5794_10_heights,ks5794_11_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
