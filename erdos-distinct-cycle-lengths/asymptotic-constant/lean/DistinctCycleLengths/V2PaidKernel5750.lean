module
public import DistinctCycleLengths.V2KernelGroup5750_00
public import DistinctCycleLengths.V2KernelGroup5750_01
public import DistinctCycleLengths.V2KernelGroup5750_02
public import DistinctCycleLengths.V2KernelGroup5750_03
public import DistinctCycleLengths.V2KernelGroup5750_04
public import DistinctCycleLengths.V2KernelGroup5750_05
public import DistinctCycleLengths.V2KernelGroup5750_06
public import DistinctCycleLengths.V2KernelGroup5750_07
public import DistinctCycleLengths.V2KernelGroup5750_08
public import DistinctCycleLengths.V2KernelGroup5750_09
public import DistinctCycleLengths.V2KernelGroup5750_10
public import DistinctCycleLengths.V2KernelGroup5750_11

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5750 : List (KRow 18 11) := ks5750_0 ++ ks5750_1 ++ ks5750_2 ++ ks5750_3 ++ ks5750_4 ++ ks5750_5 ++ ks5750_6 ++ ks5750_7 ++ ks5750_8 ++ ks5750_9 ++ ks5750_10 ++ ks5750_11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5750_paid : Coverage g5750 stateMass kernelPaying := by
  apply batched_payment g5750 lookup lookup_valid rows5750
  · simp [rows5750,ks5750_0_valid,ks5750_1_valid,ks5750_2_valid,ks5750_3_valid,ks5750_4_valid,ks5750_5_valid,ks5750_6_valid,ks5750_7_valid,ks5750_8_valid,ks5750_9_valid,ks5750_10_valid,ks5750_11_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5750,listLoad_append,ks5750_0_loads,ks5750_1_loads,ks5750_2_loads,ks5750_3_loads,ks5750_4_loads,ks5750_5_loads,ks5750_6_loads,ks5750_7_loads,ks5750_8_loads,ks5750_9_loads,ks5750_10_loads,ks5750_11_loads]
    decide +kernel
  · simp only [rows5750,listHeight_append,ks5750_0_heights,ks5750_1_heights,ks5750_2_heights,ks5750_3_heights,ks5750_4_heights,ks5750_5_heights,ks5750_6_heights,ks5750_7_heights,ks5750_8_heights,ks5750_9_heights,ks5750_10_heights,ks5750_11_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
