module
public import DistinctCycleLengths.V2KernelGroup6380_00
public import DistinctCycleLengths.V2KernelGroup6380_01
public import DistinctCycleLengths.V2KernelGroup6380_02
public import DistinctCycleLengths.V2KernelGroup6380_03
public import DistinctCycleLengths.V2KernelGroup6380_04
public import DistinctCycleLengths.V2KernelGroup6380_05
public import DistinctCycleLengths.V2KernelGroup6380_06
public import DistinctCycleLengths.V2KernelGroup6380_07
public import DistinctCycleLengths.V2KernelGroup6380_08
public import DistinctCycleLengths.V2KernelGroup6380_09
public import DistinctCycleLengths.V2KernelGroup6380_10
public import DistinctCycleLengths.V2KernelGroup6380_11
public import DistinctCycleLengths.V2KernelGroup6380_12

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows6380 : List (KRow 18 11) := ks6380_0 ++ ks6380_1 ++ ks6380_2 ++ ks6380_3 ++ ks6380_4 ++ ks6380_5 ++ ks6380_6 ++ ks6380_7 ++ ks6380_8 ++ ks6380_9 ++ ks6380_10 ++ ks6380_11 ++ ks6380_12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph6380_paid : Coverage g6380 stateMass kernelPaying := by
  apply batched_payment g6380 lookup lookup_valid rows6380
  · simp [rows6380,ks6380_0_valid,ks6380_1_valid,ks6380_2_valid,ks6380_3_valid,ks6380_4_valid,ks6380_5_valid,ks6380_6_valid,ks6380_7_valid,ks6380_8_valid,ks6380_9_valid,ks6380_10_valid,ks6380_11_valid,ks6380_12_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows6380,listLoad_append,ks6380_0_loads,ks6380_1_loads,ks6380_2_loads,ks6380_3_loads,ks6380_4_loads,ks6380_5_loads,ks6380_6_loads,ks6380_7_loads,ks6380_8_loads,ks6380_9_loads,ks6380_10_loads,ks6380_11_loads,ks6380_12_loads]
    decide +kernel
  · simp only [rows6380,listHeight_append,ks6380_0_heights,ks6380_1_heights,ks6380_2_heights,ks6380_3_heights,ks6380_4_heights,ks6380_5_heights,ks6380_6_heights,ks6380_7_heights,ks6380_8_heights,ks6380_9_heights,ks6380_10_heights,ks6380_11_heights,ks6380_12_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
