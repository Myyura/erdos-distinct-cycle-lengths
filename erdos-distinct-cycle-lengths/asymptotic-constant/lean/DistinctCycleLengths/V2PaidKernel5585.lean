module
public import DistinctCycleLengths.V2KernelGroup5585_00
public import DistinctCycleLengths.V2KernelGroup5585_01
public import DistinctCycleLengths.V2KernelGroup5585_02
public import DistinctCycleLengths.V2KernelGroup5585_03
public import DistinctCycleLengths.V2KernelGroup5585_04
public import DistinctCycleLengths.V2KernelGroup5585_05
public import DistinctCycleLengths.V2KernelGroup5585_06
public import DistinctCycleLengths.V2KernelGroup5585_07
public import DistinctCycleLengths.V2KernelGroup5585_08
public import DistinctCycleLengths.V2KernelGroup5585_09
public import DistinctCycleLengths.V2KernelGroup5585_10
public import DistinctCycleLengths.V2KernelGroup5585_11
public import DistinctCycleLengths.V2KernelGroup5585_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5585 : List (KRow 18 11) := ks5585_0 ++ ks5585_1 ++ ks5585_2 ++ ks5585_3 ++ ks5585_4 ++ ks5585_5 ++ ks5585_6 ++ ks5585_7 ++ ks5585_8 ++ ks5585_9 ++ ks5585_10 ++ ks5585_11 ++ ks5585_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5585_paid : Coverage g5585 stateMass kernelPaying := by
  apply batched_payment g5585 lookup lookup_valid rows5585
  · simp [rows5585,ks5585_0_valid,ks5585_1_valid,ks5585_2_valid,ks5585_3_valid,ks5585_4_valid,ks5585_5_valid,ks5585_6_valid,ks5585_7_valid,ks5585_8_valid,ks5585_9_valid,ks5585_10_valid,ks5585_11_valid,ks5585_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5585,listLoad_append,ks5585_0_loads,ks5585_1_loads,ks5585_2_loads,ks5585_3_loads,ks5585_4_loads,ks5585_5_loads,ks5585_6_loads,ks5585_7_loads,ks5585_8_loads,ks5585_9_loads,ks5585_10_loads,ks5585_11_loads,ks5585_12_loads]
    decide +kernel
  · simp only [rows5585,listHeight_append,ks5585_0_heights,ks5585_1_heights,ks5585_2_heights,ks5585_3_heights,ks5585_4_heights,ks5585_5_heights,ks5585_6_heights,ks5585_7_heights,ks5585_8_heights,ks5585_9_heights,ks5585_10_heights,ks5585_11_heights,ks5585_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
