module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange41984 : Checked (rawOK sweep capLookup) 41984 42016 :=
  checked_range _ 41984 32 (by decide +kernel)
private theorem maximumRange42016 : Checked (rawOK sweep capLookup) 42016 42048 :=
  checked_range _ 42016 32 (by decide +kernel)
private theorem maximumRange42048 : Checked (rawOK sweep capLookup) 42048 42080 :=
  checked_range _ 42048 32 (by decide +kernel)
private theorem maximumRange42080 : Checked (rawOK sweep capLookup) 42080 42112 :=
  checked_range _ 42080 32 (by decide +kernel)
private theorem maximumRange42112 : Checked (rawOK sweep capLookup) 42112 42144 :=
  checked_range _ 42112 32 (by decide +kernel)
private theorem maximumRange42144 : Checked (rawOK sweep capLookup) 42144 42176 :=
  checked_range _ 42144 32 (by decide +kernel)
private theorem maximumRange42176 : Checked (rawOK sweep capLookup) 42176 42208 :=
  checked_range _ 42176 32 (by decide +kernel)
private theorem maximumRange42208 : Checked (rawOK sweep capLookup) 42208 42240 :=
  checked_range _ 42208 32 (by decide +kernel)
private theorem maximumRange42240 : Checked (rawOK sweep capLookup) 42240 42272 :=
  checked_range _ 42240 32 (by decide +kernel)
private theorem maximumRange42272 : Checked (rawOK sweep capLookup) 42272 42304 :=
  checked_range _ 42272 32 (by decide +kernel)
private theorem maximumRange42304 : Checked (rawOK sweep capLookup) 42304 42336 :=
  checked_range _ 42304 32 (by decide +kernel)
private theorem maximumRange42336 : Checked (rawOK sweep capLookup) 42336 42368 :=
  checked_range _ 42336 32 (by decide +kernel)
private theorem maximumRange42368 : Checked (rawOK sweep capLookup) 42368 42400 :=
  checked_range _ 42368 32 (by decide +kernel)
private theorem maximumRange42400 : Checked (rawOK sweep capLookup) 42400 42432 :=
  checked_range _ 42400 32 (by decide +kernel)
private theorem maximumRange42432 : Checked (rawOK sweep capLookup) 42432 42464 :=
  checked_range _ 42432 32 (by decide +kernel)
private theorem maximumRange42464 : Checked (rawOK sweep capLookup) 42464 42496 :=
  checked_range _ 42464 32 (by decide +kernel)
private theorem maximumRange42496 : Checked (rawOK sweep capLookup) 42496 42528 :=
  checked_range _ 42496 32 (by decide +kernel)
private theorem maximumRange42528 : Checked (rawOK sweep capLookup) 42528 42560 :=
  checked_range _ 42528 32 (by decide +kernel)
private theorem maximumRange42560 : Checked (rawOK sweep capLookup) 42560 42592 :=
  checked_range _ 42560 32 (by decide +kernel)
private theorem maximumRange42592 : Checked (rawOK sweep capLookup) 42592 42624 :=
  checked_range _ 42592 32 (by decide +kernel)
private theorem maximumRange42624 : Checked (rawOK sweep capLookup) 42624 42656 :=
  checked_range _ 42624 32 (by decide +kernel)
private theorem maximumRange42656 : Checked (rawOK sweep capLookup) 42656 42688 :=
  checked_range _ 42656 32 (by decide +kernel)
private theorem maximumRange42688 : Checked (rawOK sweep capLookup) 42688 42720 :=
  checked_range _ 42688 32 (by decide +kernel)
private theorem maximumRange42720 : Checked (rawOK sweep capLookup) 42720 42752 :=
  checked_range _ 42720 32 (by decide +kernel)
private theorem maximumRange42752 : Checked (rawOK sweep capLookup) 42752 42784 :=
  checked_range _ 42752 32 (by decide +kernel)
private theorem maximumRange42784 : Checked (rawOK sweep capLookup) 42784 42816 :=
  checked_range _ 42784 32 (by decide +kernel)
private theorem maximumRange42816 : Checked (rawOK sweep capLookup) 42816 42848 :=
  checked_range _ 42816 32 (by decide +kernel)
private theorem maximumRange42848 : Checked (rawOK sweep capLookup) 42848 42880 :=
  checked_range _ 42848 32 (by decide +kernel)
private theorem maximumRange42880 : Checked (rawOK sweep capLookup) 42880 42912 :=
  checked_range _ 42880 32 (by decide +kernel)
private theorem maximumRange42912 : Checked (rawOK sweep capLookup) 42912 42944 :=
  checked_range _ 42912 32 (by decide +kernel)
private theorem maximumRange42944 : Checked (rawOK sweep capLookup) 42944 42976 :=
  checked_range _ 42944 32 (by decide +kernel)
private theorem maximumRange42976 : Checked (rawOK sweep capLookup) 42976 43008 :=
  checked_range _ 42976 32 (by decide +kernel)
theorem maximum41 : Checked (rawOK sweep capLookup) 41984 43008 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange41984 maximumRange42016) (Sweep.Checked.join maximumRange42048 maximumRange42080)) (Sweep.Checked.join (Sweep.Checked.join maximumRange42112 maximumRange42144) (Sweep.Checked.join maximumRange42176 maximumRange42208))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange42240 maximumRange42272) (Sweep.Checked.join maximumRange42304 maximumRange42336)) (Sweep.Checked.join (Sweep.Checked.join maximumRange42368 maximumRange42400) (Sweep.Checked.join maximumRange42432 maximumRange42464)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange42496 maximumRange42528) (Sweep.Checked.join maximumRange42560 maximumRange42592)) (Sweep.Checked.join (Sweep.Checked.join maximumRange42624 maximumRange42656) (Sweep.Checked.join maximumRange42688 maximumRange42720))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange42752 maximumRange42784) (Sweep.Checked.join maximumRange42816 maximumRange42848)) (Sweep.Checked.join (Sweep.Checked.join maximumRange42880 maximumRange42912) (Sweep.Checked.join maximumRange42944 maximumRange42976)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
