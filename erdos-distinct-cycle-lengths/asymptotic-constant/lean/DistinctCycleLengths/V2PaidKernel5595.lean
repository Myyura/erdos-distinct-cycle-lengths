module
public import DistinctCycleLengths.V2KernelGroup5595_00
public import DistinctCycleLengths.V2KernelGroup5595_01
public import DistinctCycleLengths.V2KernelGroup5595_02
public import DistinctCycleLengths.V2KernelGroup5595_03
public import DistinctCycleLengths.V2KernelGroup5595_04
public import DistinctCycleLengths.V2KernelGroup5595_05
public import DistinctCycleLengths.V2KernelGroup5595_06
public import DistinctCycleLengths.V2KernelGroup5595_07
public import DistinctCycleLengths.V2KernelGroup5595_08
public import DistinctCycleLengths.V2KernelGroup5595_09
public import DistinctCycleLengths.V2KernelGroup5595_10
public import DistinctCycleLengths.V2KernelGroup5595_11
public import DistinctCycleLengths.V2KernelGroup5595_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5595 : List (KRow 18 11) := ks5595_0 ++ ks5595_1 ++ ks5595_2 ++ ks5595_3 ++ ks5595_4 ++ ks5595_5 ++ ks5595_6 ++ ks5595_7 ++ ks5595_8 ++ ks5595_9 ++ ks5595_10 ++ ks5595_11 ++ ks5595_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5595_paid : Coverage g5595 stateMass kernelPaying := by
  apply batched_payment g5595 lookup lookup_valid rows5595
  · simp [rows5595,ks5595_0_valid,ks5595_1_valid,ks5595_2_valid,ks5595_3_valid,ks5595_4_valid,ks5595_5_valid,ks5595_6_valid,ks5595_7_valid,ks5595_8_valid,ks5595_9_valid,ks5595_10_valid,ks5595_11_valid,ks5595_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5595,listLoad_append,ks5595_0_loads,ks5595_1_loads,ks5595_2_loads,ks5595_3_loads,ks5595_4_loads,ks5595_5_loads,ks5595_6_loads,ks5595_7_loads,ks5595_8_loads,ks5595_9_loads,ks5595_10_loads,ks5595_11_loads,ks5595_12_loads]
    decide +kernel
  · simp only [rows5595,listHeight_append,ks5595_0_heights,ks5595_1_heights,ks5595_2_heights,ks5595_3_heights,ks5595_4_heights,ks5595_5_heights,ks5595_6_heights,ks5595_7_heights,ks5595_8_heights,ks5595_9_heights,ks5595_10_heights,ks5595_11_heights,ks5595_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
