module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange12288 : Checked (rawOK sweep capLookup) 12288 12320 :=
  checked_range _ 12288 32 (by decide +kernel)
private theorem maximumRange12320 : Checked (rawOK sweep capLookup) 12320 12352 :=
  checked_range _ 12320 32 (by decide +kernel)
private theorem maximumRange12352 : Checked (rawOK sweep capLookup) 12352 12384 :=
  checked_range _ 12352 32 (by decide +kernel)
private theorem maximumRange12384 : Checked (rawOK sweep capLookup) 12384 12416 :=
  checked_range _ 12384 32 (by decide +kernel)
private theorem maximumRange12416 : Checked (rawOK sweep capLookup) 12416 12448 :=
  checked_range _ 12416 32 (by decide +kernel)
private theorem maximumRange12448 : Checked (rawOK sweep capLookup) 12448 12480 :=
  checked_range _ 12448 32 (by decide +kernel)
private theorem maximumRange12480 : Checked (rawOK sweep capLookup) 12480 12512 :=
  checked_range _ 12480 32 (by decide +kernel)
private theorem maximumRange12512 : Checked (rawOK sweep capLookup) 12512 12544 :=
  checked_range _ 12512 32 (by decide +kernel)
private theorem maximumRange12544 : Checked (rawOK sweep capLookup) 12544 12576 :=
  checked_range _ 12544 32 (by decide +kernel)
private theorem maximumRange12576 : Checked (rawOK sweep capLookup) 12576 12608 :=
  checked_range _ 12576 32 (by decide +kernel)
private theorem maximumRange12608 : Checked (rawOK sweep capLookup) 12608 12640 :=
  checked_range _ 12608 32 (by decide +kernel)
private theorem maximumRange12640 : Checked (rawOK sweep capLookup) 12640 12672 :=
  checked_range _ 12640 32 (by decide +kernel)
private theorem maximumRange12672 : Checked (rawOK sweep capLookup) 12672 12704 :=
  checked_range _ 12672 32 (by decide +kernel)
private theorem maximumRange12704 : Checked (rawOK sweep capLookup) 12704 12736 :=
  checked_range _ 12704 32 (by decide +kernel)
private theorem maximumRange12736 : Checked (rawOK sweep capLookup) 12736 12768 :=
  checked_range _ 12736 32 (by decide +kernel)
private theorem maximumRange12768 : Checked (rawOK sweep capLookup) 12768 12800 :=
  checked_range _ 12768 32 (by decide +kernel)
private theorem maximumRange12800 : Checked (rawOK sweep capLookup) 12800 12832 :=
  checked_range _ 12800 32 (by decide +kernel)
private theorem maximumRange12832 : Checked (rawOK sweep capLookup) 12832 12864 :=
  checked_range _ 12832 32 (by decide +kernel)
private theorem maximumRange12864 : Checked (rawOK sweep capLookup) 12864 12896 :=
  checked_range _ 12864 32 (by decide +kernel)
private theorem maximumRange12896 : Checked (rawOK sweep capLookup) 12896 12928 :=
  checked_range _ 12896 32 (by decide +kernel)
private theorem maximumRange12928 : Checked (rawOK sweep capLookup) 12928 12960 :=
  checked_range _ 12928 32 (by decide +kernel)
private theorem maximumRange12960 : Checked (rawOK sweep capLookup) 12960 12992 :=
  checked_range _ 12960 32 (by decide +kernel)
private theorem maximumRange12992 : Checked (rawOK sweep capLookup) 12992 13024 :=
  checked_range _ 12992 32 (by decide +kernel)
private theorem maximumRange13024 : Checked (rawOK sweep capLookup) 13024 13056 :=
  checked_range _ 13024 32 (by decide +kernel)
private theorem maximumRange13056 : Checked (rawOK sweep capLookup) 13056 13088 :=
  checked_range _ 13056 32 (by decide +kernel)
private theorem maximumRange13088 : Checked (rawOK sweep capLookup) 13088 13120 :=
  checked_range _ 13088 32 (by decide +kernel)
private theorem maximumRange13120 : Checked (rawOK sweep capLookup) 13120 13152 :=
  checked_range _ 13120 32 (by decide +kernel)
private theorem maximumRange13152 : Checked (rawOK sweep capLookup) 13152 13184 :=
  checked_range _ 13152 32 (by decide +kernel)
private theorem maximumRange13184 : Checked (rawOK sweep capLookup) 13184 13216 :=
  checked_range _ 13184 32 (by decide +kernel)
private theorem maximumRange13216 : Checked (rawOK sweep capLookup) 13216 13248 :=
  checked_range _ 13216 32 (by decide +kernel)
private theorem maximumRange13248 : Checked (rawOK sweep capLookup) 13248 13280 :=
  checked_range _ 13248 32 (by decide +kernel)
private theorem maximumRange13280 : Checked (rawOK sweep capLookup) 13280 13312 :=
  checked_range _ 13280 32 (by decide +kernel)
theorem maximum12 : Checked (rawOK sweep capLookup) 12288 13312 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange12288 maximumRange12320) (Sweep.Checked.join maximumRange12352 maximumRange12384)) (Sweep.Checked.join (Sweep.Checked.join maximumRange12416 maximumRange12448) (Sweep.Checked.join maximumRange12480 maximumRange12512))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange12544 maximumRange12576) (Sweep.Checked.join maximumRange12608 maximumRange12640)) (Sweep.Checked.join (Sweep.Checked.join maximumRange12672 maximumRange12704) (Sweep.Checked.join maximumRange12736 maximumRange12768)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange12800 maximumRange12832) (Sweep.Checked.join maximumRange12864 maximumRange12896)) (Sweep.Checked.join (Sweep.Checked.join maximumRange12928 maximumRange12960) (Sweep.Checked.join maximumRange12992 maximumRange13024))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange13056 maximumRange13088) (Sweep.Checked.join maximumRange13120 maximumRange13152)) (Sweep.Checked.join (Sweep.Checked.join maximumRange13184 maximumRange13216) (Sweep.Checked.join maximumRange13248 maximumRange13280)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
