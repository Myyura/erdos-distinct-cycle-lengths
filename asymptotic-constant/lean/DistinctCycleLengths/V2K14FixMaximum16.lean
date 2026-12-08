module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange16384 : Checked (rawOK sweep capLookup) 16384 16416 :=
  checked_range _ 16384 32 (by decide +kernel)
private theorem maximumRange16416 : Checked (rawOK sweep capLookup) 16416 16448 :=
  checked_range _ 16416 32 (by decide +kernel)
private theorem maximumRange16448 : Checked (rawOK sweep capLookup) 16448 16480 :=
  checked_range _ 16448 32 (by decide +kernel)
private theorem maximumRange16480 : Checked (rawOK sweep capLookup) 16480 16512 :=
  checked_range _ 16480 32 (by decide +kernel)
private theorem maximumRange16512 : Checked (rawOK sweep capLookup) 16512 16544 :=
  checked_range _ 16512 32 (by decide +kernel)
private theorem maximumRange16544 : Checked (rawOK sweep capLookup) 16544 16576 :=
  checked_range _ 16544 32 (by decide +kernel)
private theorem maximumRange16576 : Checked (rawOK sweep capLookup) 16576 16608 :=
  checked_range _ 16576 32 (by decide +kernel)
private theorem maximumRange16608 : Checked (rawOK sweep capLookup) 16608 16640 :=
  checked_range _ 16608 32 (by decide +kernel)
private theorem maximumRange16640 : Checked (rawOK sweep capLookup) 16640 16672 :=
  checked_range _ 16640 32 (by decide +kernel)
private theorem maximumRange16672 : Checked (rawOK sweep capLookup) 16672 16704 :=
  checked_range _ 16672 32 (by decide +kernel)
private theorem maximumRange16704 : Checked (rawOK sweep capLookup) 16704 16736 :=
  checked_range _ 16704 32 (by decide +kernel)
private theorem maximumRange16736 : Checked (rawOK sweep capLookup) 16736 16768 :=
  checked_range _ 16736 32 (by decide +kernel)
private theorem maximumRange16768 : Checked (rawOK sweep capLookup) 16768 16800 :=
  checked_range _ 16768 32 (by decide +kernel)
private theorem maximumRange16800 : Checked (rawOK sweep capLookup) 16800 16832 :=
  checked_range _ 16800 32 (by decide +kernel)
private theorem maximumRange16832 : Checked (rawOK sweep capLookup) 16832 16864 :=
  checked_range _ 16832 32 (by decide +kernel)
private theorem maximumRange16864 : Checked (rawOK sweep capLookup) 16864 16896 :=
  checked_range _ 16864 32 (by decide +kernel)
private theorem maximumRange16896 : Checked (rawOK sweep capLookup) 16896 16928 :=
  checked_range _ 16896 32 (by decide +kernel)
private theorem maximumRange16928 : Checked (rawOK sweep capLookup) 16928 16960 :=
  checked_range _ 16928 32 (by decide +kernel)
private theorem maximumRange16960 : Checked (rawOK sweep capLookup) 16960 16992 :=
  checked_range _ 16960 32 (by decide +kernel)
private theorem maximumRange16992 : Checked (rawOK sweep capLookup) 16992 17024 :=
  checked_range _ 16992 32 (by decide +kernel)
private theorem maximumRange17024 : Checked (rawOK sweep capLookup) 17024 17056 :=
  checked_range _ 17024 32 (by decide +kernel)
private theorem maximumRange17056 : Checked (rawOK sweep capLookup) 17056 17088 :=
  checked_range _ 17056 32 (by decide +kernel)
private theorem maximumRange17088 : Checked (rawOK sweep capLookup) 17088 17120 :=
  checked_range _ 17088 32 (by decide +kernel)
private theorem maximumRange17120 : Checked (rawOK sweep capLookup) 17120 17152 :=
  checked_range _ 17120 32 (by decide +kernel)
private theorem maximumRange17152 : Checked (rawOK sweep capLookup) 17152 17184 :=
  checked_range _ 17152 32 (by decide +kernel)
private theorem maximumRange17184 : Checked (rawOK sweep capLookup) 17184 17216 :=
  checked_range _ 17184 32 (by decide +kernel)
private theorem maximumRange17216 : Checked (rawOK sweep capLookup) 17216 17248 :=
  checked_range _ 17216 32 (by decide +kernel)
private theorem maximumRange17248 : Checked (rawOK sweep capLookup) 17248 17280 :=
  checked_range _ 17248 32 (by decide +kernel)
private theorem maximumRange17280 : Checked (rawOK sweep capLookup) 17280 17312 :=
  checked_range _ 17280 32 (by decide +kernel)
private theorem maximumRange17312 : Checked (rawOK sweep capLookup) 17312 17344 :=
  checked_range _ 17312 32 (by decide +kernel)
private theorem maximumRange17344 : Checked (rawOK sweep capLookup) 17344 17376 :=
  checked_range _ 17344 32 (by decide +kernel)
private theorem maximumRange17376 : Checked (rawOK sweep capLookup) 17376 17408 :=
  checked_range _ 17376 32 (by decide +kernel)
theorem maximum16 : Checked (rawOK sweep capLookup) 16384 17408 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange16384 maximumRange16416) (Sweep.Checked.join maximumRange16448 maximumRange16480)) (Sweep.Checked.join (Sweep.Checked.join maximumRange16512 maximumRange16544) (Sweep.Checked.join maximumRange16576 maximumRange16608))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange16640 maximumRange16672) (Sweep.Checked.join maximumRange16704 maximumRange16736)) (Sweep.Checked.join (Sweep.Checked.join maximumRange16768 maximumRange16800) (Sweep.Checked.join maximumRange16832 maximumRange16864)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange16896 maximumRange16928) (Sweep.Checked.join maximumRange16960 maximumRange16992)) (Sweep.Checked.join (Sweep.Checked.join maximumRange17024 maximumRange17056) (Sweep.Checked.join maximumRange17088 maximumRange17120))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange17152 maximumRange17184) (Sweep.Checked.join maximumRange17216 maximumRange17248)) (Sweep.Checked.join (Sweep.Checked.join maximumRange17280 maximumRange17312) (Sweep.Checked.join maximumRange17344 maximumRange17376)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
