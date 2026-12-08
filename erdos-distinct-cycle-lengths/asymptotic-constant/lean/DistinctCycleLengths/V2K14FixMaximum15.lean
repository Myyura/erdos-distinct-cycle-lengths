module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange15360 : Checked (rawOK sweep capLookup) 15360 15392 :=
  checked_range _ 15360 32 (by decide +kernel)
private theorem maximumRange15392 : Checked (rawOK sweep capLookup) 15392 15424 :=
  checked_range _ 15392 32 (by decide +kernel)
private theorem maximumRange15424 : Checked (rawOK sweep capLookup) 15424 15456 :=
  checked_range _ 15424 32 (by decide +kernel)
private theorem maximumRange15456 : Checked (rawOK sweep capLookup) 15456 15488 :=
  checked_range _ 15456 32 (by decide +kernel)
private theorem maximumRange15488 : Checked (rawOK sweep capLookup) 15488 15520 :=
  checked_range _ 15488 32 (by decide +kernel)
private theorem maximumRange15520 : Checked (rawOK sweep capLookup) 15520 15552 :=
  checked_range _ 15520 32 (by decide +kernel)
private theorem maximumRange15552 : Checked (rawOK sweep capLookup) 15552 15584 :=
  checked_range _ 15552 32 (by decide +kernel)
private theorem maximumRange15584 : Checked (rawOK sweep capLookup) 15584 15616 :=
  checked_range _ 15584 32 (by decide +kernel)
private theorem maximumRange15616 : Checked (rawOK sweep capLookup) 15616 15648 :=
  checked_range _ 15616 32 (by decide +kernel)
private theorem maximumRange15648 : Checked (rawOK sweep capLookup) 15648 15680 :=
  checked_range _ 15648 32 (by decide +kernel)
private theorem maximumRange15680 : Checked (rawOK sweep capLookup) 15680 15712 :=
  checked_range _ 15680 32 (by decide +kernel)
private theorem maximumRange15712 : Checked (rawOK sweep capLookup) 15712 15744 :=
  checked_range _ 15712 32 (by decide +kernel)
private theorem maximumRange15744 : Checked (rawOK sweep capLookup) 15744 15776 :=
  checked_range _ 15744 32 (by decide +kernel)
private theorem maximumRange15776 : Checked (rawOK sweep capLookup) 15776 15808 :=
  checked_range _ 15776 32 (by decide +kernel)
private theorem maximumRange15808 : Checked (rawOK sweep capLookup) 15808 15840 :=
  checked_range _ 15808 32 (by decide +kernel)
private theorem maximumRange15840 : Checked (rawOK sweep capLookup) 15840 15872 :=
  checked_range _ 15840 32 (by decide +kernel)
private theorem maximumRange15872 : Checked (rawOK sweep capLookup) 15872 15904 :=
  checked_range _ 15872 32 (by decide +kernel)
private theorem maximumRange15904 : Checked (rawOK sweep capLookup) 15904 15936 :=
  checked_range _ 15904 32 (by decide +kernel)
private theorem maximumRange15936 : Checked (rawOK sweep capLookup) 15936 15968 :=
  checked_range _ 15936 32 (by decide +kernel)
private theorem maximumRange15968 : Checked (rawOK sweep capLookup) 15968 16000 :=
  checked_range _ 15968 32 (by decide +kernel)
private theorem maximumRange16000 : Checked (rawOK sweep capLookup) 16000 16032 :=
  checked_range _ 16000 32 (by decide +kernel)
private theorem maximumRange16032 : Checked (rawOK sweep capLookup) 16032 16064 :=
  checked_range _ 16032 32 (by decide +kernel)
private theorem maximumRange16064 : Checked (rawOK sweep capLookup) 16064 16096 :=
  checked_range _ 16064 32 (by decide +kernel)
private theorem maximumRange16096 : Checked (rawOK sweep capLookup) 16096 16128 :=
  checked_range _ 16096 32 (by decide +kernel)
private theorem maximumRange16128 : Checked (rawOK sweep capLookup) 16128 16160 :=
  checked_range _ 16128 32 (by decide +kernel)
private theorem maximumRange16160 : Checked (rawOK sweep capLookup) 16160 16192 :=
  checked_range _ 16160 32 (by decide +kernel)
private theorem maximumRange16192 : Checked (rawOK sweep capLookup) 16192 16224 :=
  checked_range _ 16192 32 (by decide +kernel)
private theorem maximumRange16224 : Checked (rawOK sweep capLookup) 16224 16256 :=
  checked_range _ 16224 32 (by decide +kernel)
private theorem maximumRange16256 : Checked (rawOK sweep capLookup) 16256 16288 :=
  checked_range _ 16256 32 (by decide +kernel)
private theorem maximumRange16288 : Checked (rawOK sweep capLookup) 16288 16320 :=
  checked_range _ 16288 32 (by decide +kernel)
private theorem maximumRange16320 : Checked (rawOK sweep capLookup) 16320 16352 :=
  checked_range _ 16320 32 (by decide +kernel)
private theorem maximumRange16352 : Checked (rawOK sweep capLookup) 16352 16384 :=
  checked_range _ 16352 32 (by decide +kernel)
theorem maximum15 : Checked (rawOK sweep capLookup) 15360 16384 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange15360 maximumRange15392) (Sweep.Checked.join maximumRange15424 maximumRange15456)) (Sweep.Checked.join (Sweep.Checked.join maximumRange15488 maximumRange15520) (Sweep.Checked.join maximumRange15552 maximumRange15584))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange15616 maximumRange15648) (Sweep.Checked.join maximumRange15680 maximumRange15712)) (Sweep.Checked.join (Sweep.Checked.join maximumRange15744 maximumRange15776) (Sweep.Checked.join maximumRange15808 maximumRange15840)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange15872 maximumRange15904) (Sweep.Checked.join maximumRange15936 maximumRange15968)) (Sweep.Checked.join (Sweep.Checked.join maximumRange16000 maximumRange16032) (Sweep.Checked.join maximumRange16064 maximumRange16096))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange16128 maximumRange16160) (Sweep.Checked.join maximumRange16192 maximumRange16224)) (Sweep.Checked.join (Sweep.Checked.join maximumRange16256 maximumRange16288) (Sweep.Checked.join maximumRange16320 maximumRange16352)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
