module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange17408 : Checked (rawOK sweep capLookup) 17408 17440 :=
  checked_range _ 17408 32 (by decide +kernel)
private theorem maximumRange17440 : Checked (rawOK sweep capLookup) 17440 17472 :=
  checked_range _ 17440 32 (by decide +kernel)
private theorem maximumRange17472 : Checked (rawOK sweep capLookup) 17472 17504 :=
  checked_range _ 17472 32 (by decide +kernel)
private theorem maximumRange17504 : Checked (rawOK sweep capLookup) 17504 17536 :=
  checked_range _ 17504 32 (by decide +kernel)
private theorem maximumRange17536 : Checked (rawOK sweep capLookup) 17536 17568 :=
  checked_range _ 17536 32 (by decide +kernel)
private theorem maximumRange17568 : Checked (rawOK sweep capLookup) 17568 17600 :=
  checked_range _ 17568 32 (by decide +kernel)
private theorem maximumRange17600 : Checked (rawOK sweep capLookup) 17600 17632 :=
  checked_range _ 17600 32 (by decide +kernel)
private theorem maximumRange17632 : Checked (rawOK sweep capLookup) 17632 17664 :=
  checked_range _ 17632 32 (by decide +kernel)
private theorem maximumRange17664 : Checked (rawOK sweep capLookup) 17664 17696 :=
  checked_range _ 17664 32 (by decide +kernel)
private theorem maximumRange17696 : Checked (rawOK sweep capLookup) 17696 17728 :=
  checked_range _ 17696 32 (by decide +kernel)
private theorem maximumRange17728 : Checked (rawOK sweep capLookup) 17728 17760 :=
  checked_range _ 17728 32 (by decide +kernel)
private theorem maximumRange17760 : Checked (rawOK sweep capLookup) 17760 17792 :=
  checked_range _ 17760 32 (by decide +kernel)
private theorem maximumRange17792 : Checked (rawOK sweep capLookup) 17792 17824 :=
  checked_range _ 17792 32 (by decide +kernel)
private theorem maximumRange17824 : Checked (rawOK sweep capLookup) 17824 17856 :=
  checked_range _ 17824 32 (by decide +kernel)
private theorem maximumRange17856 : Checked (rawOK sweep capLookup) 17856 17888 :=
  checked_range _ 17856 32 (by decide +kernel)
private theorem maximumRange17888 : Checked (rawOK sweep capLookup) 17888 17920 :=
  checked_range _ 17888 32 (by decide +kernel)
private theorem maximumRange17920 : Checked (rawOK sweep capLookup) 17920 17952 :=
  checked_range _ 17920 32 (by decide +kernel)
private theorem maximumRange17952 : Checked (rawOK sweep capLookup) 17952 17984 :=
  checked_range _ 17952 32 (by decide +kernel)
private theorem maximumRange17984 : Checked (rawOK sweep capLookup) 17984 18016 :=
  checked_range _ 17984 32 (by decide +kernel)
private theorem maximumRange18016 : Checked (rawOK sweep capLookup) 18016 18048 :=
  checked_range _ 18016 32 (by decide +kernel)
private theorem maximumRange18048 : Checked (rawOK sweep capLookup) 18048 18080 :=
  checked_range _ 18048 32 (by decide +kernel)
private theorem maximumRange18080 : Checked (rawOK sweep capLookup) 18080 18112 :=
  checked_range _ 18080 32 (by decide +kernel)
private theorem maximumRange18112 : Checked (rawOK sweep capLookup) 18112 18144 :=
  checked_range _ 18112 32 (by decide +kernel)
private theorem maximumRange18144 : Checked (rawOK sweep capLookup) 18144 18176 :=
  checked_range _ 18144 32 (by decide +kernel)
private theorem maximumRange18176 : Checked (rawOK sweep capLookup) 18176 18208 :=
  checked_range _ 18176 32 (by decide +kernel)
private theorem maximumRange18208 : Checked (rawOK sweep capLookup) 18208 18240 :=
  checked_range _ 18208 32 (by decide +kernel)
private theorem maximumRange18240 : Checked (rawOK sweep capLookup) 18240 18272 :=
  checked_range _ 18240 32 (by decide +kernel)
private theorem maximumRange18272 : Checked (rawOK sweep capLookup) 18272 18304 :=
  checked_range _ 18272 32 (by decide +kernel)
private theorem maximumRange18304 : Checked (rawOK sweep capLookup) 18304 18336 :=
  checked_range _ 18304 32 (by decide +kernel)
private theorem maximumRange18336 : Checked (rawOK sweep capLookup) 18336 18368 :=
  checked_range _ 18336 32 (by decide +kernel)
private theorem maximumRange18368 : Checked (rawOK sweep capLookup) 18368 18400 :=
  checked_range _ 18368 32 (by decide +kernel)
private theorem maximumRange18400 : Checked (rawOK sweep capLookup) 18400 18432 :=
  checked_range _ 18400 32 (by decide +kernel)
theorem maximum17 : Checked (rawOK sweep capLookup) 17408 18432 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange17408 maximumRange17440) (Sweep.Checked.join maximumRange17472 maximumRange17504)) (Sweep.Checked.join (Sweep.Checked.join maximumRange17536 maximumRange17568) (Sweep.Checked.join maximumRange17600 maximumRange17632))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange17664 maximumRange17696) (Sweep.Checked.join maximumRange17728 maximumRange17760)) (Sweep.Checked.join (Sweep.Checked.join maximumRange17792 maximumRange17824) (Sweep.Checked.join maximumRange17856 maximumRange17888)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange17920 maximumRange17952) (Sweep.Checked.join maximumRange17984 maximumRange18016)) (Sweep.Checked.join (Sweep.Checked.join maximumRange18048 maximumRange18080) (Sweep.Checked.join maximumRange18112 maximumRange18144))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange18176 maximumRange18208) (Sweep.Checked.join maximumRange18240 maximumRange18272)) (Sweep.Checked.join (Sweep.Checked.join maximumRange18304 maximumRange18336) (Sweep.Checked.join maximumRange18368 maximumRange18400)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
