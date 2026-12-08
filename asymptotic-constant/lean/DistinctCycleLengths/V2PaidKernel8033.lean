module
public import DistinctCycleLengths.V2KernelGroup8033_00
public import DistinctCycleLengths.V2KernelGroup8033_01
public import DistinctCycleLengths.V2KernelGroup8033_02
public import DistinctCycleLengths.V2KernelGroup8033_03
public import DistinctCycleLengths.V2KernelGroup8033_04
public import DistinctCycleLengths.V2KernelGroup8033_05
public import DistinctCycleLengths.V2KernelGroup8033_06

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows8033 : List (KRow 18 10) := ks8033_0 ++ ks8033_1 ++ ks8033_2 ++ ks8033_3 ++ ks8033_4 ++ ks8033_5 ++ ks8033_6
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph8033_paid : Coverage g8033 stateMass kernelPaying := by
  apply batched_payment g8033 lookup lookup_valid rows8033
  · simp [rows8033,ks8033_0_valid,ks8033_1_valid,ks8033_2_valid,ks8033_3_valid,ks8033_4_valid,ks8033_5_valid,ks8033_6_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows8033,listLoad_append,ks8033_0_loads,ks8033_1_loads,ks8033_2_loads,ks8033_3_loads,ks8033_4_loads,ks8033_5_loads,ks8033_6_loads]
    decide +kernel
  · simp only [rows8033,listHeight_append,ks8033_0_heights,ks8033_1_heights,ks8033_2_heights,ks8033_3_heights,ks8033_4_heights,ks8033_5_heights,ks8033_6_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
