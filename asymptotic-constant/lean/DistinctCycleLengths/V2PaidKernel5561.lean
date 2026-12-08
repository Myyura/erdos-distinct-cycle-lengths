module
public import DistinctCycleLengths.V2KernelGroup5561_00
public import DistinctCycleLengths.V2KernelGroup5561_01
public import DistinctCycleLengths.V2KernelGroup5561_02
public import DistinctCycleLengths.V2KernelGroup5561_03
public import DistinctCycleLengths.V2KernelGroup5561_04
public import DistinctCycleLengths.V2KernelGroup5561_05
public import DistinctCycleLengths.V2KernelGroup5561_06
public import DistinctCycleLengths.V2KernelGroup5561_07
public import DistinctCycleLengths.V2KernelGroup5561_08
public import DistinctCycleLengths.V2KernelGroup5561_09
public import DistinctCycleLengths.V2KernelGroup5561_10
public import DistinctCycleLengths.V2KernelGroup5561_11
public import DistinctCycleLengths.V2KernelGroup5561_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5561 : List (KRow 18 11) := ks5561_0 ++ ks5561_1 ++ ks5561_2 ++ ks5561_3 ++ ks5561_4 ++ ks5561_5 ++ ks5561_6 ++ ks5561_7 ++ ks5561_8 ++ ks5561_9 ++ ks5561_10 ++ ks5561_11 ++ ks5561_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5561_paid : Coverage g5561 stateMass kernelPaying := by
  apply batched_payment g5561 lookup lookup_valid rows5561
  · simp [rows5561,ks5561_0_valid,ks5561_1_valid,ks5561_2_valid,ks5561_3_valid,ks5561_4_valid,ks5561_5_valid,ks5561_6_valid,ks5561_7_valid,ks5561_8_valid,ks5561_9_valid,ks5561_10_valid,ks5561_11_valid,ks5561_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5561,listLoad_append,ks5561_0_loads,ks5561_1_loads,ks5561_2_loads,ks5561_3_loads,ks5561_4_loads,ks5561_5_loads,ks5561_6_loads,ks5561_7_loads,ks5561_8_loads,ks5561_9_loads,ks5561_10_loads,ks5561_11_loads,ks5561_12_loads]
    decide +kernel
  · simp only [rows5561,listHeight_append,ks5561_0_heights,ks5561_1_heights,ks5561_2_heights,ks5561_3_heights,ks5561_4_heights,ks5561_5_heights,ks5561_6_heights,ks5561_7_heights,ks5561_8_heights,ks5561_9_heights,ks5561_10_heights,ks5561_11_heights,ks5561_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
