module
public import DistinctCycleLengths.V2KernelGroup5763_00
public import DistinctCycleLengths.V2KernelGroup5763_01
public import DistinctCycleLengths.V2KernelGroup5763_02
public import DistinctCycleLengths.V2KernelGroup5763_03
public import DistinctCycleLengths.V2KernelGroup5763_04
public import DistinctCycleLengths.V2KernelGroup5763_05
public import DistinctCycleLengths.V2KernelGroup5763_06
public import DistinctCycleLengths.V2KernelGroup5763_07
public import DistinctCycleLengths.V2KernelGroup5763_08
public import DistinctCycleLengths.V2KernelGroup5763_09
public import DistinctCycleLengths.V2KernelGroup5763_10
public import DistinctCycleLengths.V2KernelGroup5763_11

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows5763 : List (KRow 18 11) := ks5763_0 ++ ks5763_1 ++ ks5763_2 ++ ks5763_3 ++ ks5763_4 ++ ks5763_5 ++ ks5763_6 ++ ks5763_7 ++ ks5763_8 ++ ks5763_9 ++ ks5763_10 ++ ks5763_11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph5763_paid : Coverage g5763 stateMass kernelPaying := by
  apply batched_payment g5763 lookup lookup_valid rows5763
  · simp [rows5763,ks5763_0_valid,ks5763_1_valid,ks5763_2_valid,ks5763_3_valid,ks5763_4_valid,ks5763_5_valid,ks5763_6_valid,ks5763_7_valid,ks5763_8_valid,ks5763_9_valid,ks5763_10_valid,ks5763_11_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows5763,listLoad_append,ks5763_0_loads,ks5763_1_loads,ks5763_2_loads,ks5763_3_loads,ks5763_4_loads,ks5763_5_loads,ks5763_6_loads,ks5763_7_loads,ks5763_8_loads,ks5763_9_loads,ks5763_10_loads,ks5763_11_loads]
    decide +kernel
  · simp only [rows5763,listHeight_append,ks5763_0_heights,ks5763_1_heights,ks5763_2_heights,ks5763_3_heights,ks5763_4_heights,ks5763_5_heights,ks5763_6_heights,ks5763_7_heights,ks5763_8_heights,ks5763_9_heights,ks5763_10_heights,ks5763_11_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
