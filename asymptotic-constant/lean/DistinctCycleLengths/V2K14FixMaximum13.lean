module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange13312 : Checked (rawOK sweep capLookup) 13312 13344 :=
  checked_range _ 13312 32 (by decide +kernel)
private theorem maximumRange13344 : Checked (rawOK sweep capLookup) 13344 13376 :=
  checked_range _ 13344 32 (by decide +kernel)
private theorem maximumRange13376 : Checked (rawOK sweep capLookup) 13376 13408 :=
  checked_range _ 13376 32 (by decide +kernel)
private theorem maximumRange13408 : Checked (rawOK sweep capLookup) 13408 13440 :=
  checked_range _ 13408 32 (by decide +kernel)
private theorem maximumRange13440 : Checked (rawOK sweep capLookup) 13440 13472 :=
  checked_range _ 13440 32 (by decide +kernel)
private theorem maximumRange13472 : Checked (rawOK sweep capLookup) 13472 13504 :=
  checked_range _ 13472 32 (by decide +kernel)
private theorem maximumRange13504 : Checked (rawOK sweep capLookup) 13504 13536 :=
  checked_range _ 13504 32 (by decide +kernel)
private theorem maximumRange13536 : Checked (rawOK sweep capLookup) 13536 13568 :=
  checked_range _ 13536 32 (by decide +kernel)
private theorem maximumRange13568 : Checked (rawOK sweep capLookup) 13568 13600 :=
  checked_range _ 13568 32 (by decide +kernel)
private theorem maximumRange13600 : Checked (rawOK sweep capLookup) 13600 13632 :=
  checked_range _ 13600 32 (by decide +kernel)
private theorem maximumRange13632 : Checked (rawOK sweep capLookup) 13632 13664 :=
  checked_range _ 13632 32 (by decide +kernel)
private theorem maximumRange13664 : Checked (rawOK sweep capLookup) 13664 13696 :=
  checked_range _ 13664 32 (by decide +kernel)
private theorem maximumRange13696 : Checked (rawOK sweep capLookup) 13696 13728 :=
  checked_range _ 13696 32 (by decide +kernel)
private theorem maximumRange13728 : Checked (rawOK sweep capLookup) 13728 13760 :=
  checked_range _ 13728 32 (by decide +kernel)
private theorem maximumRange13760 : Checked (rawOK sweep capLookup) 13760 13792 :=
  checked_range _ 13760 32 (by decide +kernel)
private theorem maximumRange13792 : Checked (rawOK sweep capLookup) 13792 13824 :=
  checked_range _ 13792 32 (by decide +kernel)
private theorem maximumRange13824 : Checked (rawOK sweep capLookup) 13824 13856 :=
  checked_range _ 13824 32 (by decide +kernel)
private theorem maximumRange13856 : Checked (rawOK sweep capLookup) 13856 13888 :=
  checked_range _ 13856 32 (by decide +kernel)
private theorem maximumRange13888 : Checked (rawOK sweep capLookup) 13888 13920 :=
  checked_range _ 13888 32 (by decide +kernel)
private theorem maximumRange13920 : Checked (rawOK sweep capLookup) 13920 13952 :=
  checked_range _ 13920 32 (by decide +kernel)
private theorem maximumRange13952 : Checked (rawOK sweep capLookup) 13952 13984 :=
  checked_range _ 13952 32 (by decide +kernel)
private theorem maximumRange13984 : Checked (rawOK sweep capLookup) 13984 14016 :=
  checked_range _ 13984 32 (by decide +kernel)
private theorem maximumRange14016 : Checked (rawOK sweep capLookup) 14016 14048 :=
  checked_range _ 14016 32 (by decide +kernel)
private theorem maximumRange14048 : Checked (rawOK sweep capLookup) 14048 14080 :=
  checked_range _ 14048 32 (by decide +kernel)
private theorem maximumRange14080 : Checked (rawOK sweep capLookup) 14080 14112 :=
  checked_range _ 14080 32 (by decide +kernel)
private theorem maximumRange14112 : Checked (rawOK sweep capLookup) 14112 14144 :=
  checked_range _ 14112 32 (by decide +kernel)
private theorem maximumRange14144 : Checked (rawOK sweep capLookup) 14144 14176 :=
  checked_range _ 14144 32 (by decide +kernel)
private theorem maximumRange14176 : Checked (rawOK sweep capLookup) 14176 14208 :=
  checked_range _ 14176 32 (by decide +kernel)
private theorem maximumRange14208 : Checked (rawOK sweep capLookup) 14208 14240 :=
  checked_range _ 14208 32 (by decide +kernel)
private theorem maximumRange14240 : Checked (rawOK sweep capLookup) 14240 14272 :=
  checked_range _ 14240 32 (by decide +kernel)
private theorem maximumRange14272 : Checked (rawOK sweep capLookup) 14272 14304 :=
  checked_range _ 14272 32 (by decide +kernel)
private theorem maximumRange14304 : Checked (rawOK sweep capLookup) 14304 14336 :=
  checked_range _ 14304 32 (by decide +kernel)
theorem maximum13 : Checked (rawOK sweep capLookup) 13312 14336 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange13312 maximumRange13344) (Sweep.Checked.join maximumRange13376 maximumRange13408)) (Sweep.Checked.join (Sweep.Checked.join maximumRange13440 maximumRange13472) (Sweep.Checked.join maximumRange13504 maximumRange13536))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange13568 maximumRange13600) (Sweep.Checked.join maximumRange13632 maximumRange13664)) (Sweep.Checked.join (Sweep.Checked.join maximumRange13696 maximumRange13728) (Sweep.Checked.join maximumRange13760 maximumRange13792)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange13824 maximumRange13856) (Sweep.Checked.join maximumRange13888 maximumRange13920)) (Sweep.Checked.join (Sweep.Checked.join maximumRange13952 maximumRange13984) (Sweep.Checked.join maximumRange14016 maximumRange14048))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange14080 maximumRange14112) (Sweep.Checked.join maximumRange14144 maximumRange14176)) (Sweep.Checked.join (Sweep.Checked.join maximumRange14208 maximumRange14240) (Sweep.Checked.join maximumRange14272 maximumRange14304)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
