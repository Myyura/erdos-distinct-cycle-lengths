module
public import DistinctCycleLengths.V2K14FixBitCount059
public import DistinctCycleLengths.V2FixedBitSheets

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows

open FixedBitSlice
set_option maxRecDepth 16000
theorem completeCounts59 : groups59.all (fastSummary 13 16384 encoded59 selection68) := by
  have final : (groups59.drop 32).all (fastSummary 13 16384 encoded59 selection68) := by decide +kernel
  have part0 := all_piece groups59 (fastSummary 13 16384 encoded59 selection68) 0 32 counts59_0 final
  exact part0
theorem ordered59 : orderedKeys 16384 groups59 := by unfold orderedKeys; decide +kernel
theorem sizes59 : (groups59.map SlotGroup.copies).sum=4228 := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows
