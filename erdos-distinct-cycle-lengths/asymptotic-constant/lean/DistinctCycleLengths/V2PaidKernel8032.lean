module
public import DistinctCycleLengths.V2KernelKeys8032

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
def rows8032 : List (KRow 23 15) := ks8032_0 ++ ks8032_1 ++ ks8032_2 ++ ks8032_3 ++ ks8032_4 ++ ks8032_5 ++ ks8032_6 ++ ks8032_7 ++ ks8032_8 ++ ks8032_9 ++ ks8032_10 ++ ks8032_11 ++ ks8032_12 ++ ks8032_13 ++ ks8032_14 ++ ks8032_15 ++ ks8032_16 ++ ks8032_17 ++ ks8032_18 ++ ks8032_19 ++ ks8032_20 ++ ks8032_21 ++ ks8032_22 ++ ks8032_23 ++ ks8032_24
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem graph8032_paid : Coverage g8032 stateMass kernelPaying := by
  apply batched_payment g8032 lookup lookup_valid rows8032
  · simp [rows8032,ks8032_0_valid,ks8032_1_valid,ks8032_2_valid,ks8032_3_valid,ks8032_4_valid,ks8032_5_valid,ks8032_6_valid,ks8032_7_valid,ks8032_8_valid,ks8032_9_valid,ks8032_10_valid,ks8032_11_valid,ks8032_12_valid,ks8032_13_valid,ks8032_14_valid,ks8032_15_valid,ks8032_16_valid,ks8032_17_valid,ks8032_18_valid,ks8032_19_valid,ks8032_20_valid,ks8032_21_valid,ks8032_22_valid,ks8032_23_valid,ks8032_24_valid]
  · apply ordered_keys
    simp only [rows8032,List.map_append,ks8032_0_keys,ks8032_1_keys,ks8032_2_keys,ks8032_3_keys,ks8032_4_keys,ks8032_5_keys,ks8032_6_keys,ks8032_7_keys,ks8032_8_keys,ks8032_9_keys,ks8032_10_keys,ks8032_11_keys,ks8032_12_keys,ks8032_13_keys,ks8032_14_keys,ks8032_15_keys,ks8032_16_keys,ks8032_17_keys,ks8032_18_keys,ks8032_19_keys,ks8032_20_keys,ks8032_21_keys,ks8032_22_keys,ks8032_23_keys,ks8032_24_keys]
    decide +kernel
  · simp only [rows8032,listLoad_append,ks8032_0_loads,ks8032_1_loads,ks8032_2_loads,ks8032_3_loads,ks8032_4_loads,ks8032_5_loads,ks8032_6_loads,ks8032_7_loads,ks8032_8_loads,ks8032_9_loads,ks8032_10_loads,ks8032_11_loads,ks8032_12_loads,ks8032_13_loads,ks8032_14_loads,ks8032_15_loads,ks8032_16_loads,ks8032_17_loads,ks8032_18_loads,ks8032_19_loads,ks8032_20_loads,ks8032_21_loads,ks8032_22_loads,ks8032_23_loads,ks8032_24_loads]
    decide +kernel
  · simp only [rows8032,listHeight_append,ks8032_0_heights,ks8032_1_heights,ks8032_2_heights,ks8032_3_heights,ks8032_4_heights,ks8032_5_heights,ks8032_6_heights,ks8032_7_heights,ks8032_8_heights,ks8032_9_heights,ks8032_10_heights,ks8032_11_heights,ks8032_12_heights,ks8032_13_heights,ks8032_14_heights,ks8032_15_heights,ks8032_16_heights,ks8032_17_heights,ks8032_18_heights,ks8032_19_heights,ks8032_20_heights,ks8032_21_heights,ks8032_22_heights,ks8032_23_heights,ks8032_24_heights]
    decide +kernel

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
