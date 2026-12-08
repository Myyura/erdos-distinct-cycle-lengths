module
public import DistinctCycleLengths.V2KernelGroup5714_00
public import DistinctCycleLengths.V2KernelGroup5714_01
public import DistinctCycleLengths.V2KernelGroup5714_02
public import DistinctCycleLengths.V2KernelGroup5714_03
public import DistinctCycleLengths.V2KernelGroup5714_04
public import DistinctCycleLengths.V2KernelGroup5714_05
public import DistinctCycleLengths.V2KernelGroup5714_06
public import DistinctCycleLengths.V2KernelGroup5714_07
public import DistinctCycleLengths.V2KernelGroup5714_08
public import DistinctCycleLengths.V2KernelGroup5714_09
public import DistinctCycleLengths.V2KernelGroup5714_10
public import DistinctCycleLengths.V2KernelGroup5714_11

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5714 : List (KRow 18 11) := ks5714_0 ++ ks5714_1 ++ ks5714_2 ++ ks5714_3 ++ ks5714_4 ++ ks5714_5 ++ ks5714_6 ++ ks5714_7 ++ ks5714_8 ++ ks5714_9 ++ ks5714_10 ++ ks5714_11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5714_paid : Coverage g5714 stateMass kernelPaying := by
  apply batched_payment g5714 lookup lookup_valid rows5714
  · simp [rows5714,ks5714_0_valid,ks5714_1_valid,ks5714_2_valid,ks5714_3_valid,ks5714_4_valid,ks5714_5_valid,ks5714_6_valid,ks5714_7_valid,ks5714_8_valid,ks5714_9_valid,ks5714_10_valid,ks5714_11_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5714,listLoad_append,ks5714_0_loads,ks5714_1_loads,ks5714_2_loads,ks5714_3_loads,ks5714_4_loads,ks5714_5_loads,ks5714_6_loads,ks5714_7_loads,ks5714_8_loads,ks5714_9_loads,ks5714_10_loads,ks5714_11_loads]
    decide +kernel
  · simp only [rows5714,listHeight_append,ks5714_0_heights,ks5714_1_heights,ks5714_2_heights,ks5714_3_heights,ks5714_4_heights,ks5714_5_heights,ks5714_6_heights,ks5714_7_heights,ks5714_8_heights,ks5714_9_heights,ks5714_10_heights,ks5714_11_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
