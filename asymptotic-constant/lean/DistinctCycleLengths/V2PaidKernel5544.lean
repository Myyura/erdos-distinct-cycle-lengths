module
public import DistinctCycleLengths.V2KernelGroup5544_00
public import DistinctCycleLengths.V2KernelGroup5544_01
public import DistinctCycleLengths.V2KernelGroup5544_02
public import DistinctCycleLengths.V2KernelGroup5544_03
public import DistinctCycleLengths.V2KernelGroup5544_04
public import DistinctCycleLengths.V2KernelGroup5544_05
public import DistinctCycleLengths.V2KernelGroup5544_06
public import DistinctCycleLengths.V2KernelGroup5544_07
public import DistinctCycleLengths.V2KernelGroup5544_08
public import DistinctCycleLengths.V2KernelGroup5544_09
public import DistinctCycleLengths.V2KernelGroup5544_10
public import DistinctCycleLengths.V2KernelGroup5544_11
public import DistinctCycleLengths.V2KernelGroup5544_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5544 : List (KRow 18 11) := ks5544_0 ++ ks5544_1 ++ ks5544_2 ++ ks5544_3 ++ ks5544_4 ++ ks5544_5 ++ ks5544_6 ++ ks5544_7 ++ ks5544_8 ++ ks5544_9 ++ ks5544_10 ++ ks5544_11 ++ ks5544_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5544_paid : Coverage g5544 stateMass kernelPaying := by
  apply batched_payment g5544 lookup lookup_valid rows5544
  · simp [rows5544,ks5544_0_valid,ks5544_1_valid,ks5544_2_valid,ks5544_3_valid,ks5544_4_valid,ks5544_5_valid,ks5544_6_valid,ks5544_7_valid,ks5544_8_valid,ks5544_9_valid,ks5544_10_valid,ks5544_11_valid,ks5544_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5544,listLoad_append,ks5544_0_loads,ks5544_1_loads,ks5544_2_loads,ks5544_3_loads,ks5544_4_loads,ks5544_5_loads,ks5544_6_loads,ks5544_7_loads,ks5544_8_loads,ks5544_9_loads,ks5544_10_loads,ks5544_11_loads,ks5544_12_loads]
    decide +kernel
  · simp only [rows5544,listHeight_append,ks5544_0_heights,ks5544_1_heights,ks5544_2_heights,ks5544_3_heights,ks5544_4_heights,ks5544_5_heights,ks5544_6_heights,ks5544_7_heights,ks5544_8_heights,ks5544_9_heights,ks5544_10_heights,ks5544_11_heights,ks5544_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
