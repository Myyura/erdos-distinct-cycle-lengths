module
public import DistinctCycleLengths.V2KernelGroup5576_00
public import DistinctCycleLengths.V2KernelGroup5576_01
public import DistinctCycleLengths.V2KernelGroup5576_02
public import DistinctCycleLengths.V2KernelGroup5576_03
public import DistinctCycleLengths.V2KernelGroup5576_04
public import DistinctCycleLengths.V2KernelGroup5576_05
public import DistinctCycleLengths.V2KernelGroup5576_06
public import DistinctCycleLengths.V2KernelGroup5576_07
public import DistinctCycleLengths.V2KernelGroup5576_08
public import DistinctCycleLengths.V2KernelGroup5576_09
public import DistinctCycleLengths.V2KernelGroup5576_10
public import DistinctCycleLengths.V2KernelGroup5576_11

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5576 : List (KRow 18 11) := ks5576_0 ++ ks5576_1 ++ ks5576_2 ++ ks5576_3 ++ ks5576_4 ++ ks5576_5 ++ ks5576_6 ++ ks5576_7 ++ ks5576_8 ++ ks5576_9 ++ ks5576_10 ++ ks5576_11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5576_paid : Coverage g5576 stateMass kernelPaying := by
  apply batched_payment g5576 lookup lookup_valid rows5576
  · simp [rows5576,ks5576_0_valid,ks5576_1_valid,ks5576_2_valid,ks5576_3_valid,ks5576_4_valid,ks5576_5_valid,ks5576_6_valid,ks5576_7_valid,ks5576_8_valid,ks5576_9_valid,ks5576_10_valid,ks5576_11_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5576,listLoad_append,ks5576_0_loads,ks5576_1_loads,ks5576_2_loads,ks5576_3_loads,ks5576_4_loads,ks5576_5_loads,ks5576_6_loads,ks5576_7_loads,ks5576_8_loads,ks5576_9_loads,ks5576_10_loads,ks5576_11_loads]
    decide +kernel
  · simp only [rows5576,listHeight_append,ks5576_0_heights,ks5576_1_heights,ks5576_2_heights,ks5576_3_heights,ks5576_4_heights,ks5576_5_heights,ks5576_6_heights,ks5576_7_heights,ks5576_8_heights,ks5576_9_heights,ks5576_10_heights,ks5576_11_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
