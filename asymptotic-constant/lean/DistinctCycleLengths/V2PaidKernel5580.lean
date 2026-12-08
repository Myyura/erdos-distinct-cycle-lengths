module
public import DistinctCycleLengths.V2KernelGroup5580_00
public import DistinctCycleLengths.V2KernelGroup5580_01
public import DistinctCycleLengths.V2KernelGroup5580_02
public import DistinctCycleLengths.V2KernelGroup5580_03
public import DistinctCycleLengths.V2KernelGroup5580_04
public import DistinctCycleLengths.V2KernelGroup5580_05
public import DistinctCycleLengths.V2KernelGroup5580_06
public import DistinctCycleLengths.V2KernelGroup5580_07
public import DistinctCycleLengths.V2KernelGroup5580_08
public import DistinctCycleLengths.V2KernelGroup5580_09
public import DistinctCycleLengths.V2KernelGroup5580_10
public import DistinctCycleLengths.V2KernelGroup5580_11
public import DistinctCycleLengths.V2KernelGroup5580_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5580 : List (KRow 18 11) := ks5580_0 ++ ks5580_1 ++ ks5580_2 ++ ks5580_3 ++ ks5580_4 ++ ks5580_5 ++ ks5580_6 ++ ks5580_7 ++ ks5580_8 ++ ks5580_9 ++ ks5580_10 ++ ks5580_11 ++ ks5580_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5580_paid : Coverage g5580 stateMass kernelPaying := by
  apply batched_payment g5580 lookup lookup_valid rows5580
  · simp [rows5580,ks5580_0_valid,ks5580_1_valid,ks5580_2_valid,ks5580_3_valid,ks5580_4_valid,ks5580_5_valid,ks5580_6_valid,ks5580_7_valid,ks5580_8_valid,ks5580_9_valid,ks5580_10_valid,ks5580_11_valid,ks5580_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5580,listLoad_append,ks5580_0_loads,ks5580_1_loads,ks5580_2_loads,ks5580_3_loads,ks5580_4_loads,ks5580_5_loads,ks5580_6_loads,ks5580_7_loads,ks5580_8_loads,ks5580_9_loads,ks5580_10_loads,ks5580_11_loads,ks5580_12_loads]
    decide +kernel
  · simp only [rows5580,listHeight_append,ks5580_0_heights,ks5580_1_heights,ks5580_2_heights,ks5580_3_heights,ks5580_4_heights,ks5580_5_heights,ks5580_6_heights,ks5580_7_heights,ks5580_8_heights,ks5580_9_heights,ks5580_10_heights,ks5580_11_heights,ks5580_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
