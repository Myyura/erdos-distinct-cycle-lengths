module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange19456 : Checked (rawOK sweep capLookup) 19456 19488 :=
  checked_range _ 19456 32 (by decide +kernel)
private theorem maximumRange19488 : Checked (rawOK sweep capLookup) 19488 19520 :=
  checked_range _ 19488 32 (by decide +kernel)
private theorem maximumRange19520 : Checked (rawOK sweep capLookup) 19520 19552 :=
  checked_range _ 19520 32 (by decide +kernel)
private theorem maximumRange19552 : Checked (rawOK sweep capLookup) 19552 19584 :=
  checked_range _ 19552 32 (by decide +kernel)
private theorem maximumRange19584 : Checked (rawOK sweep capLookup) 19584 19616 :=
  checked_range _ 19584 32 (by decide +kernel)
private theorem maximumRange19616 : Checked (rawOK sweep capLookup) 19616 19648 :=
  checked_range _ 19616 32 (by decide +kernel)
private theorem maximumRange19648 : Checked (rawOK sweep capLookup) 19648 19680 :=
  checked_range _ 19648 32 (by decide +kernel)
private theorem maximumRange19680 : Checked (rawOK sweep capLookup) 19680 19712 :=
  checked_range _ 19680 32 (by decide +kernel)
private theorem maximumRange19712 : Checked (rawOK sweep capLookup) 19712 19744 :=
  checked_range _ 19712 32 (by decide +kernel)
private theorem maximumRange19744 : Checked (rawOK sweep capLookup) 19744 19776 :=
  checked_range _ 19744 32 (by decide +kernel)
private theorem maximumRange19776 : Checked (rawOK sweep capLookup) 19776 19808 :=
  checked_range _ 19776 32 (by decide +kernel)
private theorem maximumRange19808 : Checked (rawOK sweep capLookup) 19808 19840 :=
  checked_range _ 19808 32 (by decide +kernel)
private theorem maximumRange19840 : Checked (rawOK sweep capLookup) 19840 19872 :=
  checked_range _ 19840 32 (by decide +kernel)
private theorem maximumRange19872 : Checked (rawOK sweep capLookup) 19872 19904 :=
  checked_range _ 19872 32 (by decide +kernel)
private theorem maximumRange19904 : Checked (rawOK sweep capLookup) 19904 19936 :=
  checked_range _ 19904 32 (by decide +kernel)
private theorem maximumRange19936 : Checked (rawOK sweep capLookup) 19936 19968 :=
  checked_range _ 19936 32 (by decide +kernel)
private theorem maximumRange19968 : Checked (rawOK sweep capLookup) 19968 20000 :=
  checked_range _ 19968 32 (by decide +kernel)
private theorem maximumRange20000 : Checked (rawOK sweep capLookup) 20000 20032 :=
  checked_range _ 20000 32 (by decide +kernel)
private theorem maximumRange20032 : Checked (rawOK sweep capLookup) 20032 20064 :=
  checked_range _ 20032 32 (by decide +kernel)
private theorem maximumRange20064 : Checked (rawOK sweep capLookup) 20064 20096 :=
  checked_range _ 20064 32 (by decide +kernel)
private theorem maximumRange20096 : Checked (rawOK sweep capLookup) 20096 20128 :=
  checked_range _ 20096 32 (by decide +kernel)
private theorem maximumRange20128 : Checked (rawOK sweep capLookup) 20128 20160 :=
  checked_range _ 20128 32 (by decide +kernel)
private theorem maximumRange20160 : Checked (rawOK sweep capLookup) 20160 20192 :=
  checked_range _ 20160 32 (by decide +kernel)
private theorem maximumRange20192 : Checked (rawOK sweep capLookup) 20192 20224 :=
  checked_range _ 20192 32 (by decide +kernel)
private theorem maximumRange20224 : Checked (rawOK sweep capLookup) 20224 20256 :=
  checked_range _ 20224 32 (by decide +kernel)
private theorem maximumRange20256 : Checked (rawOK sweep capLookup) 20256 20288 :=
  checked_range _ 20256 32 (by decide +kernel)
private theorem maximumRange20288 : Checked (rawOK sweep capLookup) 20288 20320 :=
  checked_range _ 20288 32 (by decide +kernel)
private theorem maximumRange20320 : Checked (rawOK sweep capLookup) 20320 20352 :=
  checked_range _ 20320 32 (by decide +kernel)
private theorem maximumRange20352 : Checked (rawOK sweep capLookup) 20352 20384 :=
  checked_range _ 20352 32 (by decide +kernel)
private theorem maximumRange20384 : Checked (rawOK sweep capLookup) 20384 20416 :=
  checked_range _ 20384 32 (by decide +kernel)
private theorem maximumRange20416 : Checked (rawOK sweep capLookup) 20416 20448 :=
  checked_range _ 20416 32 (by decide +kernel)
private theorem maximumRange20448 : Checked (rawOK sweep capLookup) 20448 20480 :=
  checked_range _ 20448 32 (by decide +kernel)
theorem maximum19 : Checked (rawOK sweep capLookup) 19456 20480 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange19456 maximumRange19488) (Sweep.Checked.join maximumRange19520 maximumRange19552)) (Sweep.Checked.join (Sweep.Checked.join maximumRange19584 maximumRange19616) (Sweep.Checked.join maximumRange19648 maximumRange19680))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange19712 maximumRange19744) (Sweep.Checked.join maximumRange19776 maximumRange19808)) (Sweep.Checked.join (Sweep.Checked.join maximumRange19840 maximumRange19872) (Sweep.Checked.join maximumRange19904 maximumRange19936)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange19968 maximumRange20000) (Sweep.Checked.join maximumRange20032 maximumRange20064)) (Sweep.Checked.join (Sweep.Checked.join maximumRange20096 maximumRange20128) (Sweep.Checked.join maximumRange20160 maximumRange20192))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange20224 maximumRange20256) (Sweep.Checked.join maximumRange20288 maximumRange20320)) (Sweep.Checked.join (Sweep.Checked.join maximumRange20352 maximumRange20384) (Sweep.Checked.join maximumRange20416 maximumRange20448)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
