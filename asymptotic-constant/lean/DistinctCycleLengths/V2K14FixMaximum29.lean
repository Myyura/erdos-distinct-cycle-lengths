module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange29696 : Checked (rawOK sweep capLookup) 29696 29728 :=
  checked_range _ 29696 32 (by decide +kernel)
private theorem maximumRange29728 : Checked (rawOK sweep capLookup) 29728 29760 :=
  checked_range _ 29728 32 (by decide +kernel)
private theorem maximumRange29760 : Checked (rawOK sweep capLookup) 29760 29792 :=
  checked_range _ 29760 32 (by decide +kernel)
private theorem maximumRange29792 : Checked (rawOK sweep capLookup) 29792 29824 :=
  checked_range _ 29792 32 (by decide +kernel)
private theorem maximumRange29824 : Checked (rawOK sweep capLookup) 29824 29856 :=
  checked_range _ 29824 32 (by decide +kernel)
private theorem maximumRange29856 : Checked (rawOK sweep capLookup) 29856 29888 :=
  checked_range _ 29856 32 (by decide +kernel)
private theorem maximumRange29888 : Checked (rawOK sweep capLookup) 29888 29920 :=
  checked_range _ 29888 32 (by decide +kernel)
private theorem maximumRange29920 : Checked (rawOK sweep capLookup) 29920 29952 :=
  checked_range _ 29920 32 (by decide +kernel)
private theorem maximumRange29952 : Checked (rawOK sweep capLookup) 29952 29984 :=
  checked_range _ 29952 32 (by decide +kernel)
private theorem maximumRange29984 : Checked (rawOK sweep capLookup) 29984 30016 :=
  checked_range _ 29984 32 (by decide +kernel)
private theorem maximumRange30016 : Checked (rawOK sweep capLookup) 30016 30048 :=
  checked_range _ 30016 32 (by decide +kernel)
private theorem maximumRange30048 : Checked (rawOK sweep capLookup) 30048 30080 :=
  checked_range _ 30048 32 (by decide +kernel)
private theorem maximumRange30080 : Checked (rawOK sweep capLookup) 30080 30112 :=
  checked_range _ 30080 32 (by decide +kernel)
private theorem maximumRange30112 : Checked (rawOK sweep capLookup) 30112 30144 :=
  checked_range _ 30112 32 (by decide +kernel)
private theorem maximumRange30144 : Checked (rawOK sweep capLookup) 30144 30176 :=
  checked_range _ 30144 32 (by decide +kernel)
private theorem maximumRange30176 : Checked (rawOK sweep capLookup) 30176 30208 :=
  checked_range _ 30176 32 (by decide +kernel)
private theorem maximumRange30208 : Checked (rawOK sweep capLookup) 30208 30240 :=
  checked_range _ 30208 32 (by decide +kernel)
private theorem maximumRange30240 : Checked (rawOK sweep capLookup) 30240 30272 :=
  checked_range _ 30240 32 (by decide +kernel)
private theorem maximumRange30272 : Checked (rawOK sweep capLookup) 30272 30304 :=
  checked_range _ 30272 32 (by decide +kernel)
private theorem maximumRange30304 : Checked (rawOK sweep capLookup) 30304 30336 :=
  checked_range _ 30304 32 (by decide +kernel)
private theorem maximumRange30336 : Checked (rawOK sweep capLookup) 30336 30368 :=
  checked_range _ 30336 32 (by decide +kernel)
private theorem maximumRange30368 : Checked (rawOK sweep capLookup) 30368 30400 :=
  checked_range _ 30368 32 (by decide +kernel)
private theorem maximumRange30400 : Checked (rawOK sweep capLookup) 30400 30432 :=
  checked_range _ 30400 32 (by decide +kernel)
private theorem maximumRange30432 : Checked (rawOK sweep capLookup) 30432 30464 :=
  checked_range _ 30432 32 (by decide +kernel)
private theorem maximumRange30464 : Checked (rawOK sweep capLookup) 30464 30496 :=
  checked_range _ 30464 32 (by decide +kernel)
private theorem maximumRange30496 : Checked (rawOK sweep capLookup) 30496 30528 :=
  checked_range _ 30496 32 (by decide +kernel)
private theorem maximumRange30528 : Checked (rawOK sweep capLookup) 30528 30560 :=
  checked_range _ 30528 32 (by decide +kernel)
private theorem maximumRange30560 : Checked (rawOK sweep capLookup) 30560 30592 :=
  checked_range _ 30560 32 (by decide +kernel)
private theorem maximumRange30592 : Checked (rawOK sweep capLookup) 30592 30624 :=
  checked_range _ 30592 32 (by decide +kernel)
private theorem maximumRange30624 : Checked (rawOK sweep capLookup) 30624 30656 :=
  checked_range _ 30624 32 (by decide +kernel)
private theorem maximumRange30656 : Checked (rawOK sweep capLookup) 30656 30688 :=
  checked_range _ 30656 32 (by decide +kernel)
private theorem maximumRange30688 : Checked (rawOK sweep capLookup) 30688 30720 :=
  checked_range _ 30688 32 (by decide +kernel)
theorem maximum29 : Checked (rawOK sweep capLookup) 29696 30720 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange29696 maximumRange29728) (Sweep.Checked.join maximumRange29760 maximumRange29792)) (Sweep.Checked.join (Sweep.Checked.join maximumRange29824 maximumRange29856) (Sweep.Checked.join maximumRange29888 maximumRange29920))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange29952 maximumRange29984) (Sweep.Checked.join maximumRange30016 maximumRange30048)) (Sweep.Checked.join (Sweep.Checked.join maximumRange30080 maximumRange30112) (Sweep.Checked.join maximumRange30144 maximumRange30176)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange30208 maximumRange30240) (Sweep.Checked.join maximumRange30272 maximumRange30304)) (Sweep.Checked.join (Sweep.Checked.join maximumRange30336 maximumRange30368) (Sweep.Checked.join maximumRange30400 maximumRange30432))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange30464 maximumRange30496) (Sweep.Checked.join maximumRange30528 maximumRange30560)) (Sweep.Checked.join (Sweep.Checked.join maximumRange30592 maximumRange30624) (Sweep.Checked.join maximumRange30656 maximumRange30688)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
