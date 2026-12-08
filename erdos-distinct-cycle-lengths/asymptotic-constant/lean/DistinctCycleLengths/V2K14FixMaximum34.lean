module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange34816 : Checked (rawOK sweep capLookup) 34816 34848 :=
  checked_range _ 34816 32 (by decide +kernel)
private theorem maximumRange34848 : Checked (rawOK sweep capLookup) 34848 34880 :=
  checked_range _ 34848 32 (by decide +kernel)
private theorem maximumRange34880 : Checked (rawOK sweep capLookup) 34880 34912 :=
  checked_range _ 34880 32 (by decide +kernel)
private theorem maximumRange34912 : Checked (rawOK sweep capLookup) 34912 34944 :=
  checked_range _ 34912 32 (by decide +kernel)
private theorem maximumRange34944 : Checked (rawOK sweep capLookup) 34944 34976 :=
  checked_range _ 34944 32 (by decide +kernel)
private theorem maximumRange34976 : Checked (rawOK sweep capLookup) 34976 35008 :=
  checked_range _ 34976 32 (by decide +kernel)
private theorem maximumRange35008 : Checked (rawOK sweep capLookup) 35008 35040 :=
  checked_range _ 35008 32 (by decide +kernel)
private theorem maximumRange35040 : Checked (rawOK sweep capLookup) 35040 35072 :=
  checked_range _ 35040 32 (by decide +kernel)
private theorem maximumRange35072 : Checked (rawOK sweep capLookup) 35072 35104 :=
  checked_range _ 35072 32 (by decide +kernel)
private theorem maximumRange35104 : Checked (rawOK sweep capLookup) 35104 35136 :=
  checked_range _ 35104 32 (by decide +kernel)
private theorem maximumRange35136 : Checked (rawOK sweep capLookup) 35136 35168 :=
  checked_range _ 35136 32 (by decide +kernel)
private theorem maximumRange35168 : Checked (rawOK sweep capLookup) 35168 35200 :=
  checked_range _ 35168 32 (by decide +kernel)
private theorem maximumRange35200 : Checked (rawOK sweep capLookup) 35200 35232 :=
  checked_range _ 35200 32 (by decide +kernel)
private theorem maximumRange35232 : Checked (rawOK sweep capLookup) 35232 35264 :=
  checked_range _ 35232 32 (by decide +kernel)
private theorem maximumRange35264 : Checked (rawOK sweep capLookup) 35264 35296 :=
  checked_range _ 35264 32 (by decide +kernel)
private theorem maximumRange35296 : Checked (rawOK sweep capLookup) 35296 35328 :=
  checked_range _ 35296 32 (by decide +kernel)
private theorem maximumRange35328 : Checked (rawOK sweep capLookup) 35328 35360 :=
  checked_range _ 35328 32 (by decide +kernel)
private theorem maximumRange35360 : Checked (rawOK sweep capLookup) 35360 35392 :=
  checked_range _ 35360 32 (by decide +kernel)
private theorem maximumRange35392 : Checked (rawOK sweep capLookup) 35392 35424 :=
  checked_range _ 35392 32 (by decide +kernel)
private theorem maximumRange35424 : Checked (rawOK sweep capLookup) 35424 35456 :=
  checked_range _ 35424 32 (by decide +kernel)
private theorem maximumRange35456 : Checked (rawOK sweep capLookup) 35456 35488 :=
  checked_range _ 35456 32 (by decide +kernel)
private theorem maximumRange35488 : Checked (rawOK sweep capLookup) 35488 35520 :=
  checked_range _ 35488 32 (by decide +kernel)
private theorem maximumRange35520 : Checked (rawOK sweep capLookup) 35520 35552 :=
  checked_range _ 35520 32 (by decide +kernel)
private theorem maximumRange35552 : Checked (rawOK sweep capLookup) 35552 35584 :=
  checked_range _ 35552 32 (by decide +kernel)
private theorem maximumRange35584 : Checked (rawOK sweep capLookup) 35584 35616 :=
  checked_range _ 35584 32 (by decide +kernel)
private theorem maximumRange35616 : Checked (rawOK sweep capLookup) 35616 35648 :=
  checked_range _ 35616 32 (by decide +kernel)
private theorem maximumRange35648 : Checked (rawOK sweep capLookup) 35648 35680 :=
  checked_range _ 35648 32 (by decide +kernel)
private theorem maximumRange35680 : Checked (rawOK sweep capLookup) 35680 35712 :=
  checked_range _ 35680 32 (by decide +kernel)
private theorem maximumRange35712 : Checked (rawOK sweep capLookup) 35712 35744 :=
  checked_range _ 35712 32 (by decide +kernel)
private theorem maximumRange35744 : Checked (rawOK sweep capLookup) 35744 35776 :=
  checked_range _ 35744 32 (by decide +kernel)
private theorem maximumRange35776 : Checked (rawOK sweep capLookup) 35776 35808 :=
  checked_range _ 35776 32 (by decide +kernel)
private theorem maximumRange35808 : Checked (rawOK sweep capLookup) 35808 35840 :=
  checked_range _ 35808 32 (by decide +kernel)
theorem maximum34 : Checked (rawOK sweep capLookup) 34816 35840 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange34816 maximumRange34848) (Sweep.Checked.join maximumRange34880 maximumRange34912)) (Sweep.Checked.join (Sweep.Checked.join maximumRange34944 maximumRange34976) (Sweep.Checked.join maximumRange35008 maximumRange35040))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange35072 maximumRange35104) (Sweep.Checked.join maximumRange35136 maximumRange35168)) (Sweep.Checked.join (Sweep.Checked.join maximumRange35200 maximumRange35232) (Sweep.Checked.join maximumRange35264 maximumRange35296)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange35328 maximumRange35360) (Sweep.Checked.join maximumRange35392 maximumRange35424)) (Sweep.Checked.join (Sweep.Checked.join maximumRange35456 maximumRange35488) (Sweep.Checked.join maximumRange35520 maximumRange35552))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange35584 maximumRange35616) (Sweep.Checked.join maximumRange35648 maximumRange35680)) (Sweep.Checked.join (Sweep.Checked.join maximumRange35712 maximumRange35744) (Sweep.Checked.join maximumRange35776 maximumRange35808)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
