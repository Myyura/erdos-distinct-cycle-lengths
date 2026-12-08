module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange24576 : Checked (rawOK sweep capLookup) 24576 24608 :=
  checked_range _ 24576 32 (by decide +kernel)
private theorem maximumRange24608 : Checked (rawOK sweep capLookup) 24608 24640 :=
  checked_range _ 24608 32 (by decide +kernel)
private theorem maximumRange24640 : Checked (rawOK sweep capLookup) 24640 24672 :=
  checked_range _ 24640 32 (by decide +kernel)
private theorem maximumRange24672 : Checked (rawOK sweep capLookup) 24672 24704 :=
  checked_range _ 24672 32 (by decide +kernel)
private theorem maximumRange24704 : Checked (rawOK sweep capLookup) 24704 24736 :=
  checked_range _ 24704 32 (by decide +kernel)
private theorem maximumRange24736 : Checked (rawOK sweep capLookup) 24736 24768 :=
  checked_range _ 24736 32 (by decide +kernel)
private theorem maximumRange24768 : Checked (rawOK sweep capLookup) 24768 24800 :=
  checked_range _ 24768 32 (by decide +kernel)
private theorem maximumRange24800 : Checked (rawOK sweep capLookup) 24800 24832 :=
  checked_range _ 24800 32 (by decide +kernel)
private theorem maximumRange24832 : Checked (rawOK sweep capLookup) 24832 24864 :=
  checked_range _ 24832 32 (by decide +kernel)
private theorem maximumRange24864 : Checked (rawOK sweep capLookup) 24864 24896 :=
  checked_range _ 24864 32 (by decide +kernel)
private theorem maximumRange24896 : Checked (rawOK sweep capLookup) 24896 24928 :=
  checked_range _ 24896 32 (by decide +kernel)
private theorem maximumRange24928 : Checked (rawOK sweep capLookup) 24928 24960 :=
  checked_range _ 24928 32 (by decide +kernel)
private theorem maximumRange24960 : Checked (rawOK sweep capLookup) 24960 24992 :=
  checked_range _ 24960 32 (by decide +kernel)
private theorem maximumRange24992 : Checked (rawOK sweep capLookup) 24992 25024 :=
  checked_range _ 24992 32 (by decide +kernel)
private theorem maximumRange25024 : Checked (rawOK sweep capLookup) 25024 25056 :=
  checked_range _ 25024 32 (by decide +kernel)
private theorem maximumRange25056 : Checked (rawOK sweep capLookup) 25056 25088 :=
  checked_range _ 25056 32 (by decide +kernel)
private theorem maximumRange25088 : Checked (rawOK sweep capLookup) 25088 25120 :=
  checked_range _ 25088 32 (by decide +kernel)
private theorem maximumRange25120 : Checked (rawOK sweep capLookup) 25120 25152 :=
  checked_range _ 25120 32 (by decide +kernel)
private theorem maximumRange25152 : Checked (rawOK sweep capLookup) 25152 25184 :=
  checked_range _ 25152 32 (by decide +kernel)
private theorem maximumRange25184 : Checked (rawOK sweep capLookup) 25184 25216 :=
  checked_range _ 25184 32 (by decide +kernel)
private theorem maximumRange25216 : Checked (rawOK sweep capLookup) 25216 25248 :=
  checked_range _ 25216 32 (by decide +kernel)
private theorem maximumRange25248 : Checked (rawOK sweep capLookup) 25248 25280 :=
  checked_range _ 25248 32 (by decide +kernel)
private theorem maximumRange25280 : Checked (rawOK sweep capLookup) 25280 25312 :=
  checked_range _ 25280 32 (by decide +kernel)
private theorem maximumRange25312 : Checked (rawOK sweep capLookup) 25312 25344 :=
  checked_range _ 25312 32 (by decide +kernel)
private theorem maximumRange25344 : Checked (rawOK sweep capLookup) 25344 25376 :=
  checked_range _ 25344 32 (by decide +kernel)
private theorem maximumRange25376 : Checked (rawOK sweep capLookup) 25376 25408 :=
  checked_range _ 25376 32 (by decide +kernel)
private theorem maximumRange25408 : Checked (rawOK sweep capLookup) 25408 25440 :=
  checked_range _ 25408 32 (by decide +kernel)
private theorem maximumRange25440 : Checked (rawOK sweep capLookup) 25440 25472 :=
  checked_range _ 25440 32 (by decide +kernel)
private theorem maximumRange25472 : Checked (rawOK sweep capLookup) 25472 25504 :=
  checked_range _ 25472 32 (by decide +kernel)
private theorem maximumRange25504 : Checked (rawOK sweep capLookup) 25504 25536 :=
  checked_range _ 25504 32 (by decide +kernel)
private theorem maximumRange25536 : Checked (rawOK sweep capLookup) 25536 25568 :=
  checked_range _ 25536 32 (by decide +kernel)
private theorem maximumRange25568 : Checked (rawOK sweep capLookup) 25568 25600 :=
  checked_range _ 25568 32 (by decide +kernel)
theorem maximum24 : Checked (rawOK sweep capLookup) 24576 25600 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange24576 maximumRange24608) (Sweep.Checked.join maximumRange24640 maximumRange24672)) (Sweep.Checked.join (Sweep.Checked.join maximumRange24704 maximumRange24736) (Sweep.Checked.join maximumRange24768 maximumRange24800))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange24832 maximumRange24864) (Sweep.Checked.join maximumRange24896 maximumRange24928)) (Sweep.Checked.join (Sweep.Checked.join maximumRange24960 maximumRange24992) (Sweep.Checked.join maximumRange25024 maximumRange25056)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange25088 maximumRange25120) (Sweep.Checked.join maximumRange25152 maximumRange25184)) (Sweep.Checked.join (Sweep.Checked.join maximumRange25216 maximumRange25248) (Sweep.Checked.join maximumRange25280 maximumRange25312))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange25344 maximumRange25376) (Sweep.Checked.join maximumRange25408 maximumRange25440)) (Sweep.Checked.join (Sweep.Checked.join maximumRange25472 maximumRange25504) (Sweep.Checked.join maximumRange25536 maximumRange25568)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
