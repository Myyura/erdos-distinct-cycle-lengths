module
public import DistinctCycleLengths.V2KernelGroup5574_00
public import DistinctCycleLengths.V2KernelGroup5574_01
public import DistinctCycleLengths.V2KernelGroup5574_02
public import DistinctCycleLengths.V2KernelGroup5574_03
public import DistinctCycleLengths.V2KernelGroup5574_04
public import DistinctCycleLengths.V2KernelGroup5574_05
public import DistinctCycleLengths.V2KernelGroup5574_06
public import DistinctCycleLengths.V2KernelGroup5574_07
public import DistinctCycleLengths.V2KernelGroup5574_08
public import DistinctCycleLengths.V2KernelGroup5574_09
public import DistinctCycleLengths.V2KernelGroup5574_10
public import DistinctCycleLengths.V2KernelGroup5574_11

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5574 : List (KRow 18 11) := ks5574_0 ++ ks5574_1 ++ ks5574_2 ++ ks5574_3 ++ ks5574_4 ++ ks5574_5 ++ ks5574_6 ++ ks5574_7 ++ ks5574_8 ++ ks5574_9 ++ ks5574_10 ++ ks5574_11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5574_paid : Coverage g5574 stateMass kernelPaying := by
  apply batched_payment g5574 lookup lookup_valid rows5574
  · simp [rows5574,ks5574_0_valid,ks5574_1_valid,ks5574_2_valid,ks5574_3_valid,ks5574_4_valid,ks5574_5_valid,ks5574_6_valid,ks5574_7_valid,ks5574_8_valid,ks5574_9_valid,ks5574_10_valid,ks5574_11_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5574,listLoad_append,ks5574_0_loads,ks5574_1_loads,ks5574_2_loads,ks5574_3_loads,ks5574_4_loads,ks5574_5_loads,ks5574_6_loads,ks5574_7_loads,ks5574_8_loads,ks5574_9_loads,ks5574_10_loads,ks5574_11_loads]
    decide +kernel
  · simp only [rows5574,listHeight_append,ks5574_0_heights,ks5574_1_heights,ks5574_2_heights,ks5574_3_heights,ks5574_4_heights,ks5574_5_heights,ks5574_6_heights,ks5574_7_heights,ks5574_8_heights,ks5574_9_heights,ks5574_10_heights,ks5574_11_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
