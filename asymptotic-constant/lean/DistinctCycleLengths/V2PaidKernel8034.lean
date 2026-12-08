module
public import DistinctCycleLengths.V2KernelGroup8034_00
public import DistinctCycleLengths.V2KernelGroup8034_01
public import DistinctCycleLengths.V2KernelGroup8034_02
public import DistinctCycleLengths.V2KernelGroup8034_03
public import DistinctCycleLengths.V2KernelGroup8034_04
public import DistinctCycleLengths.V2KernelGroup8034_05
public import DistinctCycleLengths.V2KernelGroup8034_06
public import DistinctCycleLengths.V2KernelGroup8034_07

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows8034 : List (KRow 20 11) := ks8034_0 ++ ks8034_1 ++ ks8034_2 ++ ks8034_3 ++ ks8034_4 ++ ks8034_5 ++ ks8034_6 ++ ks8034_7
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph8034_paid : Coverage g8034 stateMass kernelPaying := by
  apply batched_payment g8034 lookup lookup_valid rows8034
  · simp [rows8034,ks8034_0_valid,ks8034_1_valid,ks8034_2_valid,ks8034_3_valid,ks8034_4_valid,ks8034_5_valid,ks8034_6_valid,ks8034_7_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows8034,listLoad_append,ks8034_0_loads,ks8034_1_loads,ks8034_2_loads,ks8034_3_loads,ks8034_4_loads,ks8034_5_loads,ks8034_6_loads,ks8034_7_loads]
    decide +kernel
  · simp only [rows8034,listHeight_append,ks8034_0_heights,ks8034_1_heights,ks8034_2_heights,ks8034_3_heights,ks8034_4_heights,ks8034_5_heights,ks8034_6_heights,ks8034_7_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
