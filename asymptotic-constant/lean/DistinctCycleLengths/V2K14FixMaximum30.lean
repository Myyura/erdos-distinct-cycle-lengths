module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange30720 : Checked (rawOK sweep capLookup) 30720 30752 :=
  checked_range _ 30720 32 (by decide +kernel)
private theorem maximumRange30752 : Checked (rawOK sweep capLookup) 30752 30784 :=
  checked_range _ 30752 32 (by decide +kernel)
private theorem maximumRange30784 : Checked (rawOK sweep capLookup) 30784 30816 :=
  checked_range _ 30784 32 (by decide +kernel)
private theorem maximumRange30816 : Checked (rawOK sweep capLookup) 30816 30848 :=
  checked_range _ 30816 32 (by decide +kernel)
private theorem maximumRange30848 : Checked (rawOK sweep capLookup) 30848 30880 :=
  checked_range _ 30848 32 (by decide +kernel)
private theorem maximumRange30880 : Checked (rawOK sweep capLookup) 30880 30912 :=
  checked_range _ 30880 32 (by decide +kernel)
private theorem maximumRange30912 : Checked (rawOK sweep capLookup) 30912 30944 :=
  checked_range _ 30912 32 (by decide +kernel)
private theorem maximumRange30944 : Checked (rawOK sweep capLookup) 30944 30976 :=
  checked_range _ 30944 32 (by decide +kernel)
private theorem maximumRange30976 : Checked (rawOK sweep capLookup) 30976 31008 :=
  checked_range _ 30976 32 (by decide +kernel)
private theorem maximumRange31008 : Checked (rawOK sweep capLookup) 31008 31040 :=
  checked_range _ 31008 32 (by decide +kernel)
private theorem maximumRange31040 : Checked (rawOK sweep capLookup) 31040 31072 :=
  checked_range _ 31040 32 (by decide +kernel)
private theorem maximumRange31072 : Checked (rawOK sweep capLookup) 31072 31104 :=
  checked_range _ 31072 32 (by decide +kernel)
private theorem maximumRange31104 : Checked (rawOK sweep capLookup) 31104 31136 :=
  checked_range _ 31104 32 (by decide +kernel)
private theorem maximumRange31136 : Checked (rawOK sweep capLookup) 31136 31168 :=
  checked_range _ 31136 32 (by decide +kernel)
private theorem maximumRange31168 : Checked (rawOK sweep capLookup) 31168 31200 :=
  checked_range _ 31168 32 (by decide +kernel)
private theorem maximumRange31200 : Checked (rawOK sweep capLookup) 31200 31232 :=
  checked_range _ 31200 32 (by decide +kernel)
private theorem maximumRange31232 : Checked (rawOK sweep capLookup) 31232 31264 :=
  checked_range _ 31232 32 (by decide +kernel)
private theorem maximumRange31264 : Checked (rawOK sweep capLookup) 31264 31296 :=
  checked_range _ 31264 32 (by decide +kernel)
private theorem maximumRange31296 : Checked (rawOK sweep capLookup) 31296 31328 :=
  checked_range _ 31296 32 (by decide +kernel)
private theorem maximumRange31328 : Checked (rawOK sweep capLookup) 31328 31360 :=
  checked_range _ 31328 32 (by decide +kernel)
private theorem maximumRange31360 : Checked (rawOK sweep capLookup) 31360 31392 :=
  checked_range _ 31360 32 (by decide +kernel)
private theorem maximumRange31392 : Checked (rawOK sweep capLookup) 31392 31424 :=
  checked_range _ 31392 32 (by decide +kernel)
private theorem maximumRange31424 : Checked (rawOK sweep capLookup) 31424 31456 :=
  checked_range _ 31424 32 (by decide +kernel)
private theorem maximumRange31456 : Checked (rawOK sweep capLookup) 31456 31488 :=
  checked_range _ 31456 32 (by decide +kernel)
private theorem maximumRange31488 : Checked (rawOK sweep capLookup) 31488 31520 :=
  checked_range _ 31488 32 (by decide +kernel)
private theorem maximumRange31520 : Checked (rawOK sweep capLookup) 31520 31552 :=
  checked_range _ 31520 32 (by decide +kernel)
private theorem maximumRange31552 : Checked (rawOK sweep capLookup) 31552 31584 :=
  checked_range _ 31552 32 (by decide +kernel)
private theorem maximumRange31584 : Checked (rawOK sweep capLookup) 31584 31616 :=
  checked_range _ 31584 32 (by decide +kernel)
private theorem maximumRange31616 : Checked (rawOK sweep capLookup) 31616 31648 :=
  checked_range _ 31616 32 (by decide +kernel)
private theorem maximumRange31648 : Checked (rawOK sweep capLookup) 31648 31680 :=
  checked_range _ 31648 32 (by decide +kernel)
private theorem maximumRange31680 : Checked (rawOK sweep capLookup) 31680 31712 :=
  checked_range _ 31680 32 (by decide +kernel)
private theorem maximumRange31712 : Checked (rawOK sweep capLookup) 31712 31744 :=
  checked_range _ 31712 32 (by decide +kernel)
theorem maximum30 : Checked (rawOK sweep capLookup) 30720 31744 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange30720 maximumRange30752) (Sweep.Checked.join maximumRange30784 maximumRange30816)) (Sweep.Checked.join (Sweep.Checked.join maximumRange30848 maximumRange30880) (Sweep.Checked.join maximumRange30912 maximumRange30944))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange30976 maximumRange31008) (Sweep.Checked.join maximumRange31040 maximumRange31072)) (Sweep.Checked.join (Sweep.Checked.join maximumRange31104 maximumRange31136) (Sweep.Checked.join maximumRange31168 maximumRange31200)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange31232 maximumRange31264) (Sweep.Checked.join maximumRange31296 maximumRange31328)) (Sweep.Checked.join (Sweep.Checked.join maximumRange31360 maximumRange31392) (Sweep.Checked.join maximumRange31424 maximumRange31456))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange31488 maximumRange31520) (Sweep.Checked.join maximumRange31552 maximumRange31584)) (Sweep.Checked.join (Sweep.Checked.join maximumRange31616 maximumRange31648) (Sweep.Checked.join maximumRange31680 maximumRange31712)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
