module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange36864 : Checked (rawOK sweep capLookup) 36864 36896 :=
  checked_range _ 36864 32 (by decide +kernel)
private theorem maximumRange36896 : Checked (rawOK sweep capLookup) 36896 36928 :=
  checked_range _ 36896 32 (by decide +kernel)
private theorem maximumRange36928 : Checked (rawOK sweep capLookup) 36928 36960 :=
  checked_range _ 36928 32 (by decide +kernel)
private theorem maximumRange36960 : Checked (rawOK sweep capLookup) 36960 36992 :=
  checked_range _ 36960 32 (by decide +kernel)
private theorem maximumRange36992 : Checked (rawOK sweep capLookup) 36992 37024 :=
  checked_range _ 36992 32 (by decide +kernel)
private theorem maximumRange37024 : Checked (rawOK sweep capLookup) 37024 37056 :=
  checked_range _ 37024 32 (by decide +kernel)
private theorem maximumRange37056 : Checked (rawOK sweep capLookup) 37056 37088 :=
  checked_range _ 37056 32 (by decide +kernel)
private theorem maximumRange37088 : Checked (rawOK sweep capLookup) 37088 37120 :=
  checked_range _ 37088 32 (by decide +kernel)
private theorem maximumRange37120 : Checked (rawOK sweep capLookup) 37120 37152 :=
  checked_range _ 37120 32 (by decide +kernel)
private theorem maximumRange37152 : Checked (rawOK sweep capLookup) 37152 37184 :=
  checked_range _ 37152 32 (by decide +kernel)
private theorem maximumRange37184 : Checked (rawOK sweep capLookup) 37184 37216 :=
  checked_range _ 37184 32 (by decide +kernel)
private theorem maximumRange37216 : Checked (rawOK sweep capLookup) 37216 37248 :=
  checked_range _ 37216 32 (by decide +kernel)
private theorem maximumRange37248 : Checked (rawOK sweep capLookup) 37248 37280 :=
  checked_range _ 37248 32 (by decide +kernel)
private theorem maximumRange37280 : Checked (rawOK sweep capLookup) 37280 37312 :=
  checked_range _ 37280 32 (by decide +kernel)
private theorem maximumRange37312 : Checked (rawOK sweep capLookup) 37312 37344 :=
  checked_range _ 37312 32 (by decide +kernel)
private theorem maximumRange37344 : Checked (rawOK sweep capLookup) 37344 37376 :=
  checked_range _ 37344 32 (by decide +kernel)
private theorem maximumRange37376 : Checked (rawOK sweep capLookup) 37376 37408 :=
  checked_range _ 37376 32 (by decide +kernel)
private theorem maximumRange37408 : Checked (rawOK sweep capLookup) 37408 37440 :=
  checked_range _ 37408 32 (by decide +kernel)
private theorem maximumRange37440 : Checked (rawOK sweep capLookup) 37440 37472 :=
  checked_range _ 37440 32 (by decide +kernel)
private theorem maximumRange37472 : Checked (rawOK sweep capLookup) 37472 37504 :=
  checked_range _ 37472 32 (by decide +kernel)
private theorem maximumRange37504 : Checked (rawOK sweep capLookup) 37504 37536 :=
  checked_range _ 37504 32 (by decide +kernel)
private theorem maximumRange37536 : Checked (rawOK sweep capLookup) 37536 37568 :=
  checked_range _ 37536 32 (by decide +kernel)
private theorem maximumRange37568 : Checked (rawOK sweep capLookup) 37568 37600 :=
  checked_range _ 37568 32 (by decide +kernel)
private theorem maximumRange37600 : Checked (rawOK sweep capLookup) 37600 37632 :=
  checked_range _ 37600 32 (by decide +kernel)
private theorem maximumRange37632 : Checked (rawOK sweep capLookup) 37632 37664 :=
  checked_range _ 37632 32 (by decide +kernel)
private theorem maximumRange37664 : Checked (rawOK sweep capLookup) 37664 37696 :=
  checked_range _ 37664 32 (by decide +kernel)
private theorem maximumRange37696 : Checked (rawOK sweep capLookup) 37696 37728 :=
  checked_range _ 37696 32 (by decide +kernel)
private theorem maximumRange37728 : Checked (rawOK sweep capLookup) 37728 37760 :=
  checked_range _ 37728 32 (by decide +kernel)
private theorem maximumRange37760 : Checked (rawOK sweep capLookup) 37760 37792 :=
  checked_range _ 37760 32 (by decide +kernel)
private theorem maximumRange37792 : Checked (rawOK sweep capLookup) 37792 37824 :=
  checked_range _ 37792 32 (by decide +kernel)
private theorem maximumRange37824 : Checked (rawOK sweep capLookup) 37824 37856 :=
  checked_range _ 37824 32 (by decide +kernel)
private theorem maximumRange37856 : Checked (rawOK sweep capLookup) 37856 37888 :=
  checked_range _ 37856 32 (by decide +kernel)
theorem maximum36 : Checked (rawOK sweep capLookup) 36864 37888 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange36864 maximumRange36896) (Sweep.Checked.join maximumRange36928 maximumRange36960)) (Sweep.Checked.join (Sweep.Checked.join maximumRange36992 maximumRange37024) (Sweep.Checked.join maximumRange37056 maximumRange37088))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange37120 maximumRange37152) (Sweep.Checked.join maximumRange37184 maximumRange37216)) (Sweep.Checked.join (Sweep.Checked.join maximumRange37248 maximumRange37280) (Sweep.Checked.join maximumRange37312 maximumRange37344)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange37376 maximumRange37408) (Sweep.Checked.join maximumRange37440 maximumRange37472)) (Sweep.Checked.join (Sweep.Checked.join maximumRange37504 maximumRange37536) (Sweep.Checked.join maximumRange37568 maximumRange37600))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange37632 maximumRange37664) (Sweep.Checked.join maximumRange37696 maximumRange37728)) (Sweep.Checked.join (Sweep.Checked.join maximumRange37760 maximumRange37792) (Sweep.Checked.join maximumRange37824 maximumRange37856)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
