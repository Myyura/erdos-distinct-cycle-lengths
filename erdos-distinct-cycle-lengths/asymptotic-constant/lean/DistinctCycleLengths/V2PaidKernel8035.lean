module
public import DistinctCycleLengths.V2KernelGroup8035_00
public import DistinctCycleLengths.V2KernelGroup8035_01
public import DistinctCycleLengths.V2KernelGroup8035_02
public import DistinctCycleLengths.V2KernelGroup8035_03
public import DistinctCycleLengths.V2KernelGroup8035_04
public import DistinctCycleLengths.V2KernelGroup8035_05
public import DistinctCycleLengths.V2KernelGroup8035_06
public import DistinctCycleLengths.V2KernelGroup8035_07
public import DistinctCycleLengths.V2KernelGroup8035_08
public import DistinctCycleLengths.V2KernelGroup8035_09

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows8035 : List (KRow 22 12) := ks8035_0 ++ ks8035_1 ++ ks8035_2 ++ ks8035_3 ++ ks8035_4 ++ ks8035_5 ++ ks8035_6 ++ ks8035_7 ++ ks8035_8 ++ ks8035_9
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph8035_paid : Coverage g8035 stateMass kernelPaying := by
  apply batched_payment g8035 lookup lookup_valid rows8035
  · simp [rows8035,ks8035_0_valid,ks8035_1_valid,ks8035_2_valid,ks8035_3_valid,ks8035_4_valid,ks8035_5_valid,ks8035_6_valid,ks8035_7_valid,ks8035_8_valid,ks8035_9_valid]
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · simp only [rows8035,listLoad_append,ks8035_0_loads,ks8035_1_loads,ks8035_2_loads,ks8035_3_loads,ks8035_4_loads,ks8035_5_loads,ks8035_6_loads,ks8035_7_loads,ks8035_8_loads,ks8035_9_loads]
    decide +kernel
  · simp only [rows8035,listHeight_append,ks8035_0_heights,ks8035_1_heights,ks8035_2_heights,ks8035_3_heights,ks8035_4_heights,ks8035_5_heights,ks8035_6_heights,ks8035_7_heights,ks8035_8_heights,ks8035_9_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
