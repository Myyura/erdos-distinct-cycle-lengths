module
public import DistinctCycleLengths.V2KernelGroup5719_00
public import DistinctCycleLengths.V2KernelGroup5719_01
public import DistinctCycleLengths.V2KernelGroup5719_02
public import DistinctCycleLengths.V2KernelGroup5719_03
public import DistinctCycleLengths.V2KernelGroup5719_04
public import DistinctCycleLengths.V2KernelGroup5719_05
public import DistinctCycleLengths.V2KernelGroup5719_06
public import DistinctCycleLengths.V2KernelGroup5719_07
public import DistinctCycleLengths.V2KernelGroup5719_08
public import DistinctCycleLengths.V2KernelGroup5719_09
public import DistinctCycleLengths.V2KernelGroup5719_10
public import DistinctCycleLengths.V2KernelGroup5719_11
public import DistinctCycleLengths.V2KernelGroup5719_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5719 : List (KRow 18 11) := ks5719_0 ++ ks5719_1 ++ ks5719_2 ++ ks5719_3 ++ ks5719_4 ++ ks5719_5 ++ ks5719_6 ++ ks5719_7 ++ ks5719_8 ++ ks5719_9 ++ ks5719_10 ++ ks5719_11 ++ ks5719_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5719_paid : Coverage g5719 stateMass kernelPaying := by
  apply batched_payment g5719 lookup lookup_valid rows5719
  · simp [rows5719,ks5719_0_valid,ks5719_1_valid,ks5719_2_valid,ks5719_3_valid,ks5719_4_valid,ks5719_5_valid,ks5719_6_valid,ks5719_7_valid,ks5719_8_valid,ks5719_9_valid,ks5719_10_valid,ks5719_11_valid,ks5719_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5719,listLoad_append,ks5719_0_loads,ks5719_1_loads,ks5719_2_loads,ks5719_3_loads,ks5719_4_loads,ks5719_5_loads,ks5719_6_loads,ks5719_7_loads,ks5719_8_loads,ks5719_9_loads,ks5719_10_loads,ks5719_11_loads,ks5719_12_loads]
    decide +kernel
  · simp only [rows5719,listHeight_append,ks5719_0_heights,ks5719_1_heights,ks5719_2_heights,ks5719_3_heights,ks5719_4_heights,ks5719_5_heights,ks5719_6_heights,ks5719_7_heights,ks5719_8_heights,ks5719_9_heights,ks5719_10_heights,ks5719_11_heights,ks5719_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
