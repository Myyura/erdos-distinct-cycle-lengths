module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange38912 : Checked (rawOK sweep capLookup) 38912 38944 :=
  checked_range _ 38912 32 (by decide +kernel)
private theorem maximumRange38944 : Checked (rawOK sweep capLookup) 38944 38976 :=
  checked_range _ 38944 32 (by decide +kernel)
private theorem maximumRange38976 : Checked (rawOK sweep capLookup) 38976 39008 :=
  checked_range _ 38976 32 (by decide +kernel)
private theorem maximumRange39008 : Checked (rawOK sweep capLookup) 39008 39040 :=
  checked_range _ 39008 32 (by decide +kernel)
private theorem maximumRange39040 : Checked (rawOK sweep capLookup) 39040 39072 :=
  checked_range _ 39040 32 (by decide +kernel)
private theorem maximumRange39072 : Checked (rawOK sweep capLookup) 39072 39104 :=
  checked_range _ 39072 32 (by decide +kernel)
private theorem maximumRange39104 : Checked (rawOK sweep capLookup) 39104 39136 :=
  checked_range _ 39104 32 (by decide +kernel)
private theorem maximumRange39136 : Checked (rawOK sweep capLookup) 39136 39168 :=
  checked_range _ 39136 32 (by decide +kernel)
private theorem maximumRange39168 : Checked (rawOK sweep capLookup) 39168 39200 :=
  checked_range _ 39168 32 (by decide +kernel)
private theorem maximumRange39200 : Checked (rawOK sweep capLookup) 39200 39232 :=
  checked_range _ 39200 32 (by decide +kernel)
private theorem maximumRange39232 : Checked (rawOK sweep capLookup) 39232 39264 :=
  checked_range _ 39232 32 (by decide +kernel)
private theorem maximumRange39264 : Checked (rawOK sweep capLookup) 39264 39296 :=
  checked_range _ 39264 32 (by decide +kernel)
private theorem maximumRange39296 : Checked (rawOK sweep capLookup) 39296 39328 :=
  checked_range _ 39296 32 (by decide +kernel)
private theorem maximumRange39328 : Checked (rawOK sweep capLookup) 39328 39360 :=
  checked_range _ 39328 32 (by decide +kernel)
private theorem maximumRange39360 : Checked (rawOK sweep capLookup) 39360 39392 :=
  checked_range _ 39360 32 (by decide +kernel)
private theorem maximumRange39392 : Checked (rawOK sweep capLookup) 39392 39424 :=
  checked_range _ 39392 32 (by decide +kernel)
private theorem maximumRange39424 : Checked (rawOK sweep capLookup) 39424 39456 :=
  checked_range _ 39424 32 (by decide +kernel)
private theorem maximumRange39456 : Checked (rawOK sweep capLookup) 39456 39488 :=
  checked_range _ 39456 32 (by decide +kernel)
private theorem maximumRange39488 : Checked (rawOK sweep capLookup) 39488 39520 :=
  checked_range _ 39488 32 (by decide +kernel)
private theorem maximumRange39520 : Checked (rawOK sweep capLookup) 39520 39552 :=
  checked_range _ 39520 32 (by decide +kernel)
private theorem maximumRange39552 : Checked (rawOK sweep capLookup) 39552 39584 :=
  checked_range _ 39552 32 (by decide +kernel)
private theorem maximumRange39584 : Checked (rawOK sweep capLookup) 39584 39616 :=
  checked_range _ 39584 32 (by decide +kernel)
private theorem maximumRange39616 : Checked (rawOK sweep capLookup) 39616 39648 :=
  checked_range _ 39616 32 (by decide +kernel)
private theorem maximumRange39648 : Checked (rawOK sweep capLookup) 39648 39680 :=
  checked_range _ 39648 32 (by decide +kernel)
private theorem maximumRange39680 : Checked (rawOK sweep capLookup) 39680 39712 :=
  checked_range _ 39680 32 (by decide +kernel)
private theorem maximumRange39712 : Checked (rawOK sweep capLookup) 39712 39744 :=
  checked_range _ 39712 32 (by decide +kernel)
private theorem maximumRange39744 : Checked (rawOK sweep capLookup) 39744 39776 :=
  checked_range _ 39744 32 (by decide +kernel)
private theorem maximumRange39776 : Checked (rawOK sweep capLookup) 39776 39808 :=
  checked_range _ 39776 32 (by decide +kernel)
private theorem maximumRange39808 : Checked (rawOK sweep capLookup) 39808 39840 :=
  checked_range _ 39808 32 (by decide +kernel)
private theorem maximumRange39840 : Checked (rawOK sweep capLookup) 39840 39872 :=
  checked_range _ 39840 32 (by decide +kernel)
private theorem maximumRange39872 : Checked (rawOK sweep capLookup) 39872 39904 :=
  checked_range _ 39872 32 (by decide +kernel)
private theorem maximumRange39904 : Checked (rawOK sweep capLookup) 39904 39936 :=
  checked_range _ 39904 32 (by decide +kernel)
theorem maximum38 : Checked (rawOK sweep capLookup) 38912 39936 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange38912 maximumRange38944) (Sweep.Checked.join maximumRange38976 maximumRange39008)) (Sweep.Checked.join (Sweep.Checked.join maximumRange39040 maximumRange39072) (Sweep.Checked.join maximumRange39104 maximumRange39136))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange39168 maximumRange39200) (Sweep.Checked.join maximumRange39232 maximumRange39264)) (Sweep.Checked.join (Sweep.Checked.join maximumRange39296 maximumRange39328) (Sweep.Checked.join maximumRange39360 maximumRange39392)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange39424 maximumRange39456) (Sweep.Checked.join maximumRange39488 maximumRange39520)) (Sweep.Checked.join (Sweep.Checked.join maximumRange39552 maximumRange39584) (Sweep.Checked.join maximumRange39616 maximumRange39648))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange39680 maximumRange39712) (Sweep.Checked.join maximumRange39744 maximumRange39776)) (Sweep.Checked.join (Sweep.Checked.join maximumRange39808 maximumRange39840) (Sweep.Checked.join maximumRange39872 maximumRange39904)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
