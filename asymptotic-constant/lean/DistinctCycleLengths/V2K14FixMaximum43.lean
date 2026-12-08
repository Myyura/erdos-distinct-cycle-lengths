module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange44032 : Checked (rawOK sweep capLookup) 44032 44064 :=
  checked_range _ 44032 32 (by decide +kernel)
private theorem maximumRange44064 : Checked (rawOK sweep capLookup) 44064 44096 :=
  checked_range _ 44064 32 (by decide +kernel)
private theorem maximumRange44096 : Checked (rawOK sweep capLookup) 44096 44128 :=
  checked_range _ 44096 32 (by decide +kernel)
private theorem maximumRange44128 : Checked (rawOK sweep capLookup) 44128 44160 :=
  checked_range _ 44128 32 (by decide +kernel)
private theorem maximumRange44160 : Checked (rawOK sweep capLookup) 44160 44192 :=
  checked_range _ 44160 32 (by decide +kernel)
private theorem maximumRange44192 : Checked (rawOK sweep capLookup) 44192 44224 :=
  checked_range _ 44192 32 (by decide +kernel)
private theorem maximumRange44224 : Checked (rawOK sweep capLookup) 44224 44256 :=
  checked_range _ 44224 32 (by decide +kernel)
private theorem maximumRange44256 : Checked (rawOK sweep capLookup) 44256 44288 :=
  checked_range _ 44256 32 (by decide +kernel)
private theorem maximumRange44288 : Checked (rawOK sweep capLookup) 44288 44320 :=
  checked_range _ 44288 32 (by decide +kernel)
private theorem maximumRange44320 : Checked (rawOK sweep capLookup) 44320 44352 :=
  checked_range _ 44320 32 (by decide +kernel)
private theorem maximumRange44352 : Checked (rawOK sweep capLookup) 44352 44384 :=
  checked_range _ 44352 32 (by decide +kernel)
private theorem maximumRange44384 : Checked (rawOK sweep capLookup) 44384 44416 :=
  checked_range _ 44384 32 (by decide +kernel)
private theorem maximumRange44416 : Checked (rawOK sweep capLookup) 44416 44448 :=
  checked_range _ 44416 32 (by decide +kernel)
private theorem maximumRange44448 : Checked (rawOK sweep capLookup) 44448 44480 :=
  checked_range _ 44448 32 (by decide +kernel)
private theorem maximumRange44480 : Checked (rawOK sweep capLookup) 44480 44512 :=
  checked_range _ 44480 32 (by decide +kernel)
private theorem maximumRange44512 : Checked (rawOK sweep capLookup) 44512 44544 :=
  checked_range _ 44512 32 (by decide +kernel)
private theorem maximumRange44544 : Checked (rawOK sweep capLookup) 44544 44576 :=
  checked_range _ 44544 32 (by decide +kernel)
private theorem maximumRange44576 : Checked (rawOK sweep capLookup) 44576 44608 :=
  checked_range _ 44576 32 (by decide +kernel)
private theorem maximumRange44608 : Checked (rawOK sweep capLookup) 44608 44640 :=
  checked_range _ 44608 32 (by decide +kernel)
private theorem maximumRange44640 : Checked (rawOK sweep capLookup) 44640 44672 :=
  checked_range _ 44640 32 (by decide +kernel)
private theorem maximumRange44672 : Checked (rawOK sweep capLookup) 44672 44704 :=
  checked_range _ 44672 32 (by decide +kernel)
private theorem maximumRange44704 : Checked (rawOK sweep capLookup) 44704 44736 :=
  checked_range _ 44704 32 (by decide +kernel)
private theorem maximumRange44736 : Checked (rawOK sweep capLookup) 44736 44768 :=
  checked_range _ 44736 32 (by decide +kernel)
private theorem maximumRange44768 : Checked (rawOK sweep capLookup) 44768 44800 :=
  checked_range _ 44768 32 (by decide +kernel)
private theorem maximumRange44800 : Checked (rawOK sweep capLookup) 44800 44832 :=
  checked_range _ 44800 32 (by decide +kernel)
private theorem maximumRange44832 : Checked (rawOK sweep capLookup) 44832 44864 :=
  checked_range _ 44832 32 (by decide +kernel)
private theorem maximumRange44864 : Checked (rawOK sweep capLookup) 44864 44896 :=
  checked_range _ 44864 32 (by decide +kernel)
private theorem maximumRange44896 : Checked (rawOK sweep capLookup) 44896 44928 :=
  checked_range _ 44896 32 (by decide +kernel)
private theorem maximumRange44928 : Checked (rawOK sweep capLookup) 44928 44960 :=
  checked_range _ 44928 32 (by decide +kernel)
private theorem maximumRange44960 : Checked (rawOK sweep capLookup) 44960 44992 :=
  checked_range _ 44960 32 (by decide +kernel)
private theorem maximumRange44992 : Checked (rawOK sweep capLookup) 44992 45024 :=
  checked_range _ 44992 32 (by decide +kernel)
private theorem maximumRange45024 : Checked (rawOK sweep capLookup) 45024 45056 :=
  checked_range _ 45024 32 (by decide +kernel)
theorem maximum43 : Checked (rawOK sweep capLookup) 44032 45056 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange44032 maximumRange44064) (Sweep.Checked.join maximumRange44096 maximumRange44128)) (Sweep.Checked.join (Sweep.Checked.join maximumRange44160 maximumRange44192) (Sweep.Checked.join maximumRange44224 maximumRange44256))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange44288 maximumRange44320) (Sweep.Checked.join maximumRange44352 maximumRange44384)) (Sweep.Checked.join (Sweep.Checked.join maximumRange44416 maximumRange44448) (Sweep.Checked.join maximumRange44480 maximumRange44512)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange44544 maximumRange44576) (Sweep.Checked.join maximumRange44608 maximumRange44640)) (Sweep.Checked.join (Sweep.Checked.join maximumRange44672 maximumRange44704) (Sweep.Checked.join maximumRange44736 maximumRange44768))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange44800 maximumRange44832) (Sweep.Checked.join maximumRange44864 maximumRange44896)) (Sweep.Checked.join (Sweep.Checked.join maximumRange44928 maximumRange44960) (Sweep.Checked.join maximumRange44992 maximumRange45024)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
