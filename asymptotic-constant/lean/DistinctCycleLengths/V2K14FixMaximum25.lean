module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange25600 : Checked (rawOK sweep capLookup) 25600 25632 :=
  checked_range _ 25600 32 (by decide +kernel)
private theorem maximumRange25632 : Checked (rawOK sweep capLookup) 25632 25664 :=
  checked_range _ 25632 32 (by decide +kernel)
private theorem maximumRange25664 : Checked (rawOK sweep capLookup) 25664 25696 :=
  checked_range _ 25664 32 (by decide +kernel)
private theorem maximumRange25696 : Checked (rawOK sweep capLookup) 25696 25728 :=
  checked_range _ 25696 32 (by decide +kernel)
private theorem maximumRange25728 : Checked (rawOK sweep capLookup) 25728 25760 :=
  checked_range _ 25728 32 (by decide +kernel)
private theorem maximumRange25760 : Checked (rawOK sweep capLookup) 25760 25792 :=
  checked_range _ 25760 32 (by decide +kernel)
private theorem maximumRange25792 : Checked (rawOK sweep capLookup) 25792 25824 :=
  checked_range _ 25792 32 (by decide +kernel)
private theorem maximumRange25824 : Checked (rawOK sweep capLookup) 25824 25856 :=
  checked_range _ 25824 32 (by decide +kernel)
private theorem maximumRange25856 : Checked (rawOK sweep capLookup) 25856 25888 :=
  checked_range _ 25856 32 (by decide +kernel)
private theorem maximumRange25888 : Checked (rawOK sweep capLookup) 25888 25920 :=
  checked_range _ 25888 32 (by decide +kernel)
private theorem maximumRange25920 : Checked (rawOK sweep capLookup) 25920 25952 :=
  checked_range _ 25920 32 (by decide +kernel)
private theorem maximumRange25952 : Checked (rawOK sweep capLookup) 25952 25984 :=
  checked_range _ 25952 32 (by decide +kernel)
private theorem maximumRange25984 : Checked (rawOK sweep capLookup) 25984 26016 :=
  checked_range _ 25984 32 (by decide +kernel)
private theorem maximumRange26016 : Checked (rawOK sweep capLookup) 26016 26048 :=
  checked_range _ 26016 32 (by decide +kernel)
private theorem maximumRange26048 : Checked (rawOK sweep capLookup) 26048 26080 :=
  checked_range _ 26048 32 (by decide +kernel)
private theorem maximumRange26080 : Checked (rawOK sweep capLookup) 26080 26112 :=
  checked_range _ 26080 32 (by decide +kernel)
private theorem maximumRange26112 : Checked (rawOK sweep capLookup) 26112 26144 :=
  checked_range _ 26112 32 (by decide +kernel)
private theorem maximumRange26144 : Checked (rawOK sweep capLookup) 26144 26176 :=
  checked_range _ 26144 32 (by decide +kernel)
private theorem maximumRange26176 : Checked (rawOK sweep capLookup) 26176 26208 :=
  checked_range _ 26176 32 (by decide +kernel)
private theorem maximumRange26208 : Checked (rawOK sweep capLookup) 26208 26240 :=
  checked_range _ 26208 32 (by decide +kernel)
private theorem maximumRange26240 : Checked (rawOK sweep capLookup) 26240 26272 :=
  checked_range _ 26240 32 (by decide +kernel)
private theorem maximumRange26272 : Checked (rawOK sweep capLookup) 26272 26304 :=
  checked_range _ 26272 32 (by decide +kernel)
private theorem maximumRange26304 : Checked (rawOK sweep capLookup) 26304 26336 :=
  checked_range _ 26304 32 (by decide +kernel)
private theorem maximumRange26336 : Checked (rawOK sweep capLookup) 26336 26368 :=
  checked_range _ 26336 32 (by decide +kernel)
private theorem maximumRange26368 : Checked (rawOK sweep capLookup) 26368 26400 :=
  checked_range _ 26368 32 (by decide +kernel)
private theorem maximumRange26400 : Checked (rawOK sweep capLookup) 26400 26432 :=
  checked_range _ 26400 32 (by decide +kernel)
private theorem maximumRange26432 : Checked (rawOK sweep capLookup) 26432 26464 :=
  checked_range _ 26432 32 (by decide +kernel)
private theorem maximumRange26464 : Checked (rawOK sweep capLookup) 26464 26496 :=
  checked_range _ 26464 32 (by decide +kernel)
private theorem maximumRange26496 : Checked (rawOK sweep capLookup) 26496 26528 :=
  checked_range _ 26496 32 (by decide +kernel)
private theorem maximumRange26528 : Checked (rawOK sweep capLookup) 26528 26560 :=
  checked_range _ 26528 32 (by decide +kernel)
private theorem maximumRange26560 : Checked (rawOK sweep capLookup) 26560 26592 :=
  checked_range _ 26560 32 (by decide +kernel)
private theorem maximumRange26592 : Checked (rawOK sweep capLookup) 26592 26624 :=
  checked_range _ 26592 32 (by decide +kernel)
theorem maximum25 : Checked (rawOK sweep capLookup) 25600 26624 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange25600 maximumRange25632) (Sweep.Checked.join maximumRange25664 maximumRange25696)) (Sweep.Checked.join (Sweep.Checked.join maximumRange25728 maximumRange25760) (Sweep.Checked.join maximumRange25792 maximumRange25824))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange25856 maximumRange25888) (Sweep.Checked.join maximumRange25920 maximumRange25952)) (Sweep.Checked.join (Sweep.Checked.join maximumRange25984 maximumRange26016) (Sweep.Checked.join maximumRange26048 maximumRange26080)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange26112 maximumRange26144) (Sweep.Checked.join maximumRange26176 maximumRange26208)) (Sweep.Checked.join (Sweep.Checked.join maximumRange26240 maximumRange26272) (Sweep.Checked.join maximumRange26304 maximumRange26336))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange26368 maximumRange26400) (Sweep.Checked.join maximumRange26432 maximumRange26464)) (Sweep.Checked.join (Sweep.Checked.join maximumRange26496 maximumRange26528) (Sweep.Checked.join maximumRange26560 maximumRange26592)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
