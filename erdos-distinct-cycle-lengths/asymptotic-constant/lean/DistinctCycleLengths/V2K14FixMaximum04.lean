module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange4096 : Checked (rawOK sweep capLookup) 4096 4128 :=
  checked_range _ 4096 32 (by decide +kernel)
private theorem maximumRange4128 : Checked (rawOK sweep capLookup) 4128 4160 :=
  checked_range _ 4128 32 (by decide +kernel)
private theorem maximumRange4160 : Checked (rawOK sweep capLookup) 4160 4192 :=
  checked_range _ 4160 32 (by decide +kernel)
private theorem maximumRange4192 : Checked (rawOK sweep capLookup) 4192 4224 :=
  checked_range _ 4192 32 (by decide +kernel)
private theorem maximumRange4224 : Checked (rawOK sweep capLookup) 4224 4256 :=
  checked_range _ 4224 32 (by decide +kernel)
private theorem maximumRange4256 : Checked (rawOK sweep capLookup) 4256 4288 :=
  checked_range _ 4256 32 (by decide +kernel)
private theorem maximumRange4288 : Checked (rawOK sweep capLookup) 4288 4320 :=
  checked_range _ 4288 32 (by decide +kernel)
private theorem maximumRange4320 : Checked (rawOK sweep capLookup) 4320 4352 :=
  checked_range _ 4320 32 (by decide +kernel)
private theorem maximumRange4352 : Checked (rawOK sweep capLookup) 4352 4384 :=
  checked_range _ 4352 32 (by decide +kernel)
private theorem maximumRange4384 : Checked (rawOK sweep capLookup) 4384 4416 :=
  checked_range _ 4384 32 (by decide +kernel)
private theorem maximumRange4416 : Checked (rawOK sweep capLookup) 4416 4448 :=
  checked_range _ 4416 32 (by decide +kernel)
private theorem maximumRange4448 : Checked (rawOK sweep capLookup) 4448 4480 :=
  checked_range _ 4448 32 (by decide +kernel)
private theorem maximumRange4480 : Checked (rawOK sweep capLookup) 4480 4512 :=
  checked_range _ 4480 32 (by decide +kernel)
private theorem maximumRange4512 : Checked (rawOK sweep capLookup) 4512 4544 :=
  checked_range _ 4512 32 (by decide +kernel)
private theorem maximumRange4544 : Checked (rawOK sweep capLookup) 4544 4576 :=
  checked_range _ 4544 32 (by decide +kernel)
private theorem maximumRange4576 : Checked (rawOK sweep capLookup) 4576 4608 :=
  checked_range _ 4576 32 (by decide +kernel)
private theorem maximumRange4608 : Checked (rawOK sweep capLookup) 4608 4640 :=
  checked_range _ 4608 32 (by decide +kernel)
private theorem maximumRange4640 : Checked (rawOK sweep capLookup) 4640 4672 :=
  checked_range _ 4640 32 (by decide +kernel)
private theorem maximumRange4672 : Checked (rawOK sweep capLookup) 4672 4704 :=
  checked_range _ 4672 32 (by decide +kernel)
private theorem maximumRange4704 : Checked (rawOK sweep capLookup) 4704 4736 :=
  checked_range _ 4704 32 (by decide +kernel)
private theorem maximumRange4736 : Checked (rawOK sweep capLookup) 4736 4768 :=
  checked_range _ 4736 32 (by decide +kernel)
private theorem maximumRange4768 : Checked (rawOK sweep capLookup) 4768 4800 :=
  checked_range _ 4768 32 (by decide +kernel)
private theorem maximumRange4800 : Checked (rawOK sweep capLookup) 4800 4832 :=
  checked_range _ 4800 32 (by decide +kernel)
private theorem maximumRange4832 : Checked (rawOK sweep capLookup) 4832 4864 :=
  checked_range _ 4832 32 (by decide +kernel)
private theorem maximumRange4864 : Checked (rawOK sweep capLookup) 4864 4896 :=
  checked_range _ 4864 32 (by decide +kernel)
private theorem maximumRange4896 : Checked (rawOK sweep capLookup) 4896 4928 :=
  checked_range _ 4896 32 (by decide +kernel)
private theorem maximumRange4928 : Checked (rawOK sweep capLookup) 4928 4960 :=
  checked_range _ 4928 32 (by decide +kernel)
private theorem maximumRange4960 : Checked (rawOK sweep capLookup) 4960 4992 :=
  checked_range _ 4960 32 (by decide +kernel)
private theorem maximumRange4992 : Checked (rawOK sweep capLookup) 4992 5024 :=
  checked_range _ 4992 32 (by decide +kernel)
private theorem maximumRange5024 : Checked (rawOK sweep capLookup) 5024 5056 :=
  checked_range _ 5024 32 (by decide +kernel)
private theorem maximumRange5056 : Checked (rawOK sweep capLookup) 5056 5088 :=
  checked_range _ 5056 32 (by decide +kernel)
private theorem maximumRange5088 : Checked (rawOK sweep capLookup) 5088 5120 :=
  checked_range _ 5088 32 (by decide +kernel)
theorem maximum4 : Checked (rawOK sweep capLookup) 4096 5120 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange4096 maximumRange4128) (Sweep.Checked.join maximumRange4160 maximumRange4192)) (Sweep.Checked.join (Sweep.Checked.join maximumRange4224 maximumRange4256) (Sweep.Checked.join maximumRange4288 maximumRange4320))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange4352 maximumRange4384) (Sweep.Checked.join maximumRange4416 maximumRange4448)) (Sweep.Checked.join (Sweep.Checked.join maximumRange4480 maximumRange4512) (Sweep.Checked.join maximumRange4544 maximumRange4576)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange4608 maximumRange4640) (Sweep.Checked.join maximumRange4672 maximumRange4704)) (Sweep.Checked.join (Sweep.Checked.join maximumRange4736 maximumRange4768) (Sweep.Checked.join maximumRange4800 maximumRange4832))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange4864 maximumRange4896) (Sweep.Checked.join maximumRange4928 maximumRange4960)) (Sweep.Checked.join (Sweep.Checked.join maximumRange4992 maximumRange5024) (Sweep.Checked.join maximumRange5056 maximumRange5088)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
