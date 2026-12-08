module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange35840 : Checked (rawOK sweep capLookup) 35840 35872 :=
  checked_range _ 35840 32 (by decide +kernel)
private theorem maximumRange35872 : Checked (rawOK sweep capLookup) 35872 35904 :=
  checked_range _ 35872 32 (by decide +kernel)
private theorem maximumRange35904 : Checked (rawOK sweep capLookup) 35904 35936 :=
  checked_range _ 35904 32 (by decide +kernel)
private theorem maximumRange35936 : Checked (rawOK sweep capLookup) 35936 35968 :=
  checked_range _ 35936 32 (by decide +kernel)
private theorem maximumRange35968 : Checked (rawOK sweep capLookup) 35968 36000 :=
  checked_range _ 35968 32 (by decide +kernel)
private theorem maximumRange36000 : Checked (rawOK sweep capLookup) 36000 36032 :=
  checked_range _ 36000 32 (by decide +kernel)
private theorem maximumRange36032 : Checked (rawOK sweep capLookup) 36032 36064 :=
  checked_range _ 36032 32 (by decide +kernel)
private theorem maximumRange36064 : Checked (rawOK sweep capLookup) 36064 36096 :=
  checked_range _ 36064 32 (by decide +kernel)
private theorem maximumRange36096 : Checked (rawOK sweep capLookup) 36096 36128 :=
  checked_range _ 36096 32 (by decide +kernel)
private theorem maximumRange36128 : Checked (rawOK sweep capLookup) 36128 36160 :=
  checked_range _ 36128 32 (by decide +kernel)
private theorem maximumRange36160 : Checked (rawOK sweep capLookup) 36160 36192 :=
  checked_range _ 36160 32 (by decide +kernel)
private theorem maximumRange36192 : Checked (rawOK sweep capLookup) 36192 36224 :=
  checked_range _ 36192 32 (by decide +kernel)
private theorem maximumRange36224 : Checked (rawOK sweep capLookup) 36224 36256 :=
  checked_range _ 36224 32 (by decide +kernel)
private theorem maximumRange36256 : Checked (rawOK sweep capLookup) 36256 36288 :=
  checked_range _ 36256 32 (by decide +kernel)
private theorem maximumRange36288 : Checked (rawOK sweep capLookup) 36288 36320 :=
  checked_range _ 36288 32 (by decide +kernel)
private theorem maximumRange36320 : Checked (rawOK sweep capLookup) 36320 36352 :=
  checked_range _ 36320 32 (by decide +kernel)
private theorem maximumRange36352 : Checked (rawOK sweep capLookup) 36352 36384 :=
  checked_range _ 36352 32 (by decide +kernel)
private theorem maximumRange36384 : Checked (rawOK sweep capLookup) 36384 36416 :=
  checked_range _ 36384 32 (by decide +kernel)
private theorem maximumRange36416 : Checked (rawOK sweep capLookup) 36416 36448 :=
  checked_range _ 36416 32 (by decide +kernel)
private theorem maximumRange36448 : Checked (rawOK sweep capLookup) 36448 36480 :=
  checked_range _ 36448 32 (by decide +kernel)
private theorem maximumRange36480 : Checked (rawOK sweep capLookup) 36480 36512 :=
  checked_range _ 36480 32 (by decide +kernel)
private theorem maximumRange36512 : Checked (rawOK sweep capLookup) 36512 36544 :=
  checked_range _ 36512 32 (by decide +kernel)
private theorem maximumRange36544 : Checked (rawOK sweep capLookup) 36544 36576 :=
  checked_range _ 36544 32 (by decide +kernel)
private theorem maximumRange36576 : Checked (rawOK sweep capLookup) 36576 36608 :=
  checked_range _ 36576 32 (by decide +kernel)
private theorem maximumRange36608 : Checked (rawOK sweep capLookup) 36608 36640 :=
  checked_range _ 36608 32 (by decide +kernel)
private theorem maximumRange36640 : Checked (rawOK sweep capLookup) 36640 36672 :=
  checked_range _ 36640 32 (by decide +kernel)
private theorem maximumRange36672 : Checked (rawOK sweep capLookup) 36672 36704 :=
  checked_range _ 36672 32 (by decide +kernel)
private theorem maximumRange36704 : Checked (rawOK sweep capLookup) 36704 36736 :=
  checked_range _ 36704 32 (by decide +kernel)
private theorem maximumRange36736 : Checked (rawOK sweep capLookup) 36736 36768 :=
  checked_range _ 36736 32 (by decide +kernel)
private theorem maximumRange36768 : Checked (rawOK sweep capLookup) 36768 36800 :=
  checked_range _ 36768 32 (by decide +kernel)
private theorem maximumRange36800 : Checked (rawOK sweep capLookup) 36800 36832 :=
  checked_range _ 36800 32 (by decide +kernel)
private theorem maximumRange36832 : Checked (rawOK sweep capLookup) 36832 36864 :=
  checked_range _ 36832 32 (by decide +kernel)
theorem maximum35 : Checked (rawOK sweep capLookup) 35840 36864 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange35840 maximumRange35872) (Sweep.Checked.join maximumRange35904 maximumRange35936)) (Sweep.Checked.join (Sweep.Checked.join maximumRange35968 maximumRange36000) (Sweep.Checked.join maximumRange36032 maximumRange36064))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange36096 maximumRange36128) (Sweep.Checked.join maximumRange36160 maximumRange36192)) (Sweep.Checked.join (Sweep.Checked.join maximumRange36224 maximumRange36256) (Sweep.Checked.join maximumRange36288 maximumRange36320)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange36352 maximumRange36384) (Sweep.Checked.join maximumRange36416 maximumRange36448)) (Sweep.Checked.join (Sweep.Checked.join maximumRange36480 maximumRange36512) (Sweep.Checked.join maximumRange36544 maximumRange36576))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange36608 maximumRange36640) (Sweep.Checked.join maximumRange36672 maximumRange36704)) (Sweep.Checked.join (Sweep.Checked.join maximumRange36736 maximumRange36768) (Sweep.Checked.join maximumRange36800 maximumRange36832)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
