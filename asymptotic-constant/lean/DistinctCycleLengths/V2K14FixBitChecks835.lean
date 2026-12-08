module
public import DistinctCycleLengths.V2K14FixBitCount835
public import DistinctCycleLengths.V2FixedBitSheets

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows

open FixedBitSlice
set_option maxRecDepth 16000
theorem completeCounts835 : groups835.all (fastSummary 12 65536 encoded835 selection47) := by
  have final : (groups835.drop 1536).all (fastSummary 12 65536 encoded835 selection47) := by decide +kernel
  have part47 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1504 32 counts835_47 final
  have part46 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1472 32 counts835_46 part47
  have part45 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1440 32 counts835_45 part46
  have part44 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1408 32 counts835_44 part45
  have part43 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1376 32 counts835_43 part44
  have part42 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1344 32 counts835_42 part43
  have part41 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1312 32 counts835_41 part42
  have part40 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1280 32 counts835_40 part41
  have part39 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1248 32 counts835_39 part40
  have part38 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1216 32 counts835_38 part39
  have part37 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1184 32 counts835_37 part38
  have part36 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1152 32 counts835_36 part37
  have part35 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1120 32 counts835_35 part36
  have part34 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1088 32 counts835_34 part35
  have part33 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1056 32 counts835_33 part34
  have part32 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 1024 32 counts835_32 part33
  have part31 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 992 32 counts835_31 part32
  have part30 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 960 32 counts835_30 part31
  have part29 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 928 32 counts835_29 part30
  have part28 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 896 32 counts835_28 part29
  have part27 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 864 32 counts835_27 part28
  have part26 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 832 32 counts835_26 part27
  have part25 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 800 32 counts835_25 part26
  have part24 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 768 32 counts835_24 part25
  have part23 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 736 32 counts835_23 part24
  have part22 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 704 32 counts835_22 part23
  have part21 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 672 32 counts835_21 part22
  have part20 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 640 32 counts835_20 part21
  have part19 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 608 32 counts835_19 part20
  have part18 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 576 32 counts835_18 part19
  have part17 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 544 32 counts835_17 part18
  have part16 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 512 32 counts835_16 part17
  have part15 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 480 32 counts835_15 part16
  have part14 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 448 32 counts835_14 part15
  have part13 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 416 32 counts835_13 part14
  have part12 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 384 32 counts835_12 part13
  have part11 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 352 32 counts835_11 part12
  have part10 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 320 32 counts835_10 part11
  have part9 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 288 32 counts835_9 part10
  have part8 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 256 32 counts835_8 part9
  have part7 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 224 32 counts835_7 part8
  have part6 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 192 32 counts835_6 part7
  have part5 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 160 32 counts835_5 part6
  have part4 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 128 32 counts835_4 part5
  have part3 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 96 32 counts835_3 part4
  have part2 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 64 32 counts835_2 part3
  have part1 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 32 32 counts835_1 part2
  have part0 := all_piece groups835 (fastSummary 12 65536 encoded835 selection47) 0 32 counts835_0 part1
  exact part0
theorem ordered835 : orderedKeys 65536 groups835 := by unfold orderedKeys; decide +kernel
theorem sizes835 : (groups835.map SlotGroup.copies).sum=1828 := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows
