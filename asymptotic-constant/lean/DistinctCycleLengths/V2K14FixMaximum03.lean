module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange3072 : Checked (rawOK sweep capLookup) 3072 3104 :=
  checked_range _ 3072 32 (by decide +kernel)
private theorem maximumRange3104 : Checked (rawOK sweep capLookup) 3104 3136 :=
  checked_range _ 3104 32 (by decide +kernel)
private theorem maximumRange3136 : Checked (rawOK sweep capLookup) 3136 3168 :=
  checked_range _ 3136 32 (by decide +kernel)
private theorem maximumRange3168 : Checked (rawOK sweep capLookup) 3168 3200 :=
  checked_range _ 3168 32 (by decide +kernel)
private theorem maximumRange3200 : Checked (rawOK sweep capLookup) 3200 3232 :=
  checked_range _ 3200 32 (by decide +kernel)
private theorem maximumRange3232 : Checked (rawOK sweep capLookup) 3232 3264 :=
  checked_range _ 3232 32 (by decide +kernel)
private theorem maximumRange3264 : Checked (rawOK sweep capLookup) 3264 3296 :=
  checked_range _ 3264 32 (by decide +kernel)
private theorem maximumRange3296 : Checked (rawOK sweep capLookup) 3296 3328 :=
  checked_range _ 3296 32 (by decide +kernel)
private theorem maximumRange3328 : Checked (rawOK sweep capLookup) 3328 3360 :=
  checked_range _ 3328 32 (by decide +kernel)
private theorem maximumRange3360 : Checked (rawOK sweep capLookup) 3360 3392 :=
  checked_range _ 3360 32 (by decide +kernel)
private theorem maximumRange3392 : Checked (rawOK sweep capLookup) 3392 3424 :=
  checked_range _ 3392 32 (by decide +kernel)
private theorem maximumRange3424 : Checked (rawOK sweep capLookup) 3424 3456 :=
  checked_range _ 3424 32 (by decide +kernel)
private theorem maximumRange3456 : Checked (rawOK sweep capLookup) 3456 3488 :=
  checked_range _ 3456 32 (by decide +kernel)
private theorem maximumRange3488 : Checked (rawOK sweep capLookup) 3488 3520 :=
  checked_range _ 3488 32 (by decide +kernel)
private theorem maximumRange3520 : Checked (rawOK sweep capLookup) 3520 3552 :=
  checked_range _ 3520 32 (by decide +kernel)
private theorem maximumRange3552 : Checked (rawOK sweep capLookup) 3552 3584 :=
  checked_range _ 3552 32 (by decide +kernel)
private theorem maximumRange3584 : Checked (rawOK sweep capLookup) 3584 3616 :=
  checked_range _ 3584 32 (by decide +kernel)
private theorem maximumRange3616 : Checked (rawOK sweep capLookup) 3616 3648 :=
  checked_range _ 3616 32 (by decide +kernel)
private theorem maximumRange3648 : Checked (rawOK sweep capLookup) 3648 3680 :=
  checked_range _ 3648 32 (by decide +kernel)
private theorem maximumRange3680 : Checked (rawOK sweep capLookup) 3680 3712 :=
  checked_range _ 3680 32 (by decide +kernel)
private theorem maximumRange3712 : Checked (rawOK sweep capLookup) 3712 3744 :=
  checked_range _ 3712 32 (by decide +kernel)
private theorem maximumRange3744 : Checked (rawOK sweep capLookup) 3744 3776 :=
  checked_range _ 3744 32 (by decide +kernel)
private theorem maximumRange3776 : Checked (rawOK sweep capLookup) 3776 3808 :=
  checked_range _ 3776 32 (by decide +kernel)
private theorem maximumRange3808 : Checked (rawOK sweep capLookup) 3808 3840 :=
  checked_range _ 3808 32 (by decide +kernel)
private theorem maximumRange3840 : Checked (rawOK sweep capLookup) 3840 3872 :=
  checked_range _ 3840 32 (by decide +kernel)
private theorem maximumRange3872 : Checked (rawOK sweep capLookup) 3872 3904 :=
  checked_range _ 3872 32 (by decide +kernel)
private theorem maximumRange3904 : Checked (rawOK sweep capLookup) 3904 3936 :=
  checked_range _ 3904 32 (by decide +kernel)
private theorem maximumRange3936 : Checked (rawOK sweep capLookup) 3936 3968 :=
  checked_range _ 3936 32 (by decide +kernel)
private theorem maximumRange3968 : Checked (rawOK sweep capLookup) 3968 4000 :=
  checked_range _ 3968 32 (by decide +kernel)
private theorem maximumRange4000 : Checked (rawOK sweep capLookup) 4000 4032 :=
  checked_range _ 4000 32 (by decide +kernel)
private theorem maximumRange4032 : Checked (rawOK sweep capLookup) 4032 4064 :=
  checked_range _ 4032 32 (by decide +kernel)
private theorem maximumRange4064 : Checked (rawOK sweep capLookup) 4064 4096 :=
  checked_range _ 4064 32 (by decide +kernel)
theorem maximum3 : Checked (rawOK sweep capLookup) 3072 4096 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange3072 maximumRange3104) (Sweep.Checked.join maximumRange3136 maximumRange3168)) (Sweep.Checked.join (Sweep.Checked.join maximumRange3200 maximumRange3232) (Sweep.Checked.join maximumRange3264 maximumRange3296))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange3328 maximumRange3360) (Sweep.Checked.join maximumRange3392 maximumRange3424)) (Sweep.Checked.join (Sweep.Checked.join maximumRange3456 maximumRange3488) (Sweep.Checked.join maximumRange3520 maximumRange3552)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange3584 maximumRange3616) (Sweep.Checked.join maximumRange3648 maximumRange3680)) (Sweep.Checked.join (Sweep.Checked.join maximumRange3712 maximumRange3744) (Sweep.Checked.join maximumRange3776 maximumRange3808))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange3840 maximumRange3872) (Sweep.Checked.join maximumRange3904 maximumRange3936)) (Sweep.Checked.join (Sweep.Checked.join maximumRange3968 maximumRange4000) (Sweep.Checked.join maximumRange4032 maximumRange4064)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
