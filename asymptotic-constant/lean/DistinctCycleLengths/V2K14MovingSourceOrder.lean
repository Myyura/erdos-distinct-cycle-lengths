module
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem lookupBlock00 : (List.range' 0 128).map rawLookup = block00 := by rfl

theorem lookupBlock01 : (List.range' 128 128).map rawLookup = block01 := by rfl

theorem lookupBlock02 : (List.range' 256 128).map rawLookup = block02 := by rfl

theorem lookupBlock03 : (List.range' 384 128).map rawLookup = block03 := by rfl

theorem lookupBlock04 : (List.range' 512 128).map rawLookup = block04 := by rfl

theorem lookupBlock05 : (List.range' 640 128).map rawLookup = block05 := by rfl

theorem lookupBlock06 : (List.range' 768 128).map rawLookup = block06 := by rfl

theorem lookupBlock07 : (List.range' 896 128).map rawLookup = block07 := by rfl

theorem lookupBlock08 : (List.range' 1024 128).map rawLookup = block08 := by rfl

theorem lookupBlock09 : (List.range' 1152 128).map rawLookup = block09 := by rfl

theorem lookupBlock10 : (List.range' 1280 128).map rawLookup = block10 := by rfl

theorem lookupBlock11 : (List.range' 1408 128).map rawLookup = block11 := by rfl

theorem lookupBlock12 : (List.range' 1536 128).map rawLookup = block12 := by rfl

theorem lookupBlock13 : (List.range' 1664 128).map rawLookup = block13 := by rfl

theorem lookupBlock14 : (List.range' 1792 128).map rawLookup = block14 := by rfl

theorem lookupBlock15 : (List.range' 1920 128).map rawLookup = block15 := by rfl

theorem lookupBlock16 : (List.range' 2048 128).map rawLookup = block16 := by rfl

theorem lookupBlock17 : (List.range' 2176 128).map rawLookup = block17 := by rfl

theorem lookupBlock18 : (List.range' 2304 128).map rawLookup = block18 := by rfl

theorem lookupBlock19 : (List.range' 2432 128).map rawLookup = block19 := by rfl

theorem lookupBlock20 : (List.range' 2560 128).map rawLookup = block20 := by rfl

theorem lookupBlock21 : (List.range' 2688 128).map rawLookup = block21 := by rfl

theorem lookupBlock22 : (List.range' 2816 128).map rawLookup = block22 := by rfl

theorem lookupBlock23 : (List.range' 2944 128).map rawLookup = block23 := by rfl

theorem lookupBlock24 : (List.range' 3072 78).map rawLookup = block24 := by rfl

def catalogueRows := block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24

theorem indexRanges : List.range 3150 = (List.range' 0 128) ++ (List.range' 128 128) ++ (List.range' 256 128) ++ (List.range' 384 128) ++ (List.range' 512 128) ++ (List.range' 640 128) ++ (List.range' 768 128) ++ (List.range' 896 128) ++ (List.range' 1024 128) ++ (List.range' 1152 128) ++ (List.range' 1280 128) ++ (List.range' 1408 128) ++ (List.range' 1536 128) ++ (List.range' 1664 128) ++ (List.range' 1792 128) ++ (List.range' 1920 128) ++ (List.range' 2048 128) ++ (List.range' 2176 128) ++ (List.range' 2304 128) ++ (List.range' 2432 128) ++ (List.range' 2560 128) ++ (List.range' 2688 128) ++ (List.range' 2816 128) ++ (List.range' 2944 128) ++ (List.range' 3072 78) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
