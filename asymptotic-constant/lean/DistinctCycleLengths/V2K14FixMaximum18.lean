module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange18432 : Checked (rawOK sweep capLookup) 18432 18464 :=
  checked_range _ 18432 32 (by decide +kernel)
private theorem maximumRange18464 : Checked (rawOK sweep capLookup) 18464 18496 :=
  checked_range _ 18464 32 (by decide +kernel)
private theorem maximumRange18496 : Checked (rawOK sweep capLookup) 18496 18528 :=
  checked_range _ 18496 32 (by decide +kernel)
private theorem maximumRange18528 : Checked (rawOK sweep capLookup) 18528 18560 :=
  checked_range _ 18528 32 (by decide +kernel)
private theorem maximumRange18560 : Checked (rawOK sweep capLookup) 18560 18592 :=
  checked_range _ 18560 32 (by decide +kernel)
private theorem maximumRange18592 : Checked (rawOK sweep capLookup) 18592 18624 :=
  checked_range _ 18592 32 (by decide +kernel)
private theorem maximumRange18624 : Checked (rawOK sweep capLookup) 18624 18656 :=
  checked_range _ 18624 32 (by decide +kernel)
private theorem maximumRange18656 : Checked (rawOK sweep capLookup) 18656 18688 :=
  checked_range _ 18656 32 (by decide +kernel)
private theorem maximumRange18688 : Checked (rawOK sweep capLookup) 18688 18720 :=
  checked_range _ 18688 32 (by decide +kernel)
private theorem maximumRange18720 : Checked (rawOK sweep capLookup) 18720 18752 :=
  checked_range _ 18720 32 (by decide +kernel)
private theorem maximumRange18752 : Checked (rawOK sweep capLookup) 18752 18784 :=
  checked_range _ 18752 32 (by decide +kernel)
private theorem maximumRange18784 : Checked (rawOK sweep capLookup) 18784 18816 :=
  checked_range _ 18784 32 (by decide +kernel)
private theorem maximumRange18816 : Checked (rawOK sweep capLookup) 18816 18848 :=
  checked_range _ 18816 32 (by decide +kernel)
private theorem maximumRange18848 : Checked (rawOK sweep capLookup) 18848 18880 :=
  checked_range _ 18848 32 (by decide +kernel)
private theorem maximumRange18880 : Checked (rawOK sweep capLookup) 18880 18912 :=
  checked_range _ 18880 32 (by decide +kernel)
private theorem maximumRange18912 : Checked (rawOK sweep capLookup) 18912 18944 :=
  checked_range _ 18912 32 (by decide +kernel)
private theorem maximumRange18944 : Checked (rawOK sweep capLookup) 18944 18976 :=
  checked_range _ 18944 32 (by decide +kernel)
private theorem maximumRange18976 : Checked (rawOK sweep capLookup) 18976 19008 :=
  checked_range _ 18976 32 (by decide +kernel)
private theorem maximumRange19008 : Checked (rawOK sweep capLookup) 19008 19040 :=
  checked_range _ 19008 32 (by decide +kernel)
private theorem maximumRange19040 : Checked (rawOK sweep capLookup) 19040 19072 :=
  checked_range _ 19040 32 (by decide +kernel)
private theorem maximumRange19072 : Checked (rawOK sweep capLookup) 19072 19104 :=
  checked_range _ 19072 32 (by decide +kernel)
private theorem maximumRange19104 : Checked (rawOK sweep capLookup) 19104 19136 :=
  checked_range _ 19104 32 (by decide +kernel)
private theorem maximumRange19136 : Checked (rawOK sweep capLookup) 19136 19168 :=
  checked_range _ 19136 32 (by decide +kernel)
private theorem maximumRange19168 : Checked (rawOK sweep capLookup) 19168 19200 :=
  checked_range _ 19168 32 (by decide +kernel)
private theorem maximumRange19200 : Checked (rawOK sweep capLookup) 19200 19232 :=
  checked_range _ 19200 32 (by decide +kernel)
private theorem maximumRange19232 : Checked (rawOK sweep capLookup) 19232 19264 :=
  checked_range _ 19232 32 (by decide +kernel)
private theorem maximumRange19264 : Checked (rawOK sweep capLookup) 19264 19296 :=
  checked_range _ 19264 32 (by decide +kernel)
private theorem maximumRange19296 : Checked (rawOK sweep capLookup) 19296 19328 :=
  checked_range _ 19296 32 (by decide +kernel)
private theorem maximumRange19328 : Checked (rawOK sweep capLookup) 19328 19360 :=
  checked_range _ 19328 32 (by decide +kernel)
private theorem maximumRange19360 : Checked (rawOK sweep capLookup) 19360 19392 :=
  checked_range _ 19360 32 (by decide +kernel)
private theorem maximumRange19392 : Checked (rawOK sweep capLookup) 19392 19424 :=
  checked_range _ 19392 32 (by decide +kernel)
private theorem maximumRange19424 : Checked (rawOK sweep capLookup) 19424 19456 :=
  checked_range _ 19424 32 (by decide +kernel)
theorem maximum18 : Checked (rawOK sweep capLookup) 18432 19456 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange18432 maximumRange18464) (Sweep.Checked.join maximumRange18496 maximumRange18528)) (Sweep.Checked.join (Sweep.Checked.join maximumRange18560 maximumRange18592) (Sweep.Checked.join maximumRange18624 maximumRange18656))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange18688 maximumRange18720) (Sweep.Checked.join maximumRange18752 maximumRange18784)) (Sweep.Checked.join (Sweep.Checked.join maximumRange18816 maximumRange18848) (Sweep.Checked.join maximumRange18880 maximumRange18912)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange18944 maximumRange18976) (Sweep.Checked.join maximumRange19008 maximumRange19040)) (Sweep.Checked.join (Sweep.Checked.join maximumRange19072 maximumRange19104) (Sweep.Checked.join maximumRange19136 maximumRange19168))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange19200 maximumRange19232) (Sweep.Checked.join maximumRange19264 maximumRange19296)) (Sweep.Checked.join (Sweep.Checked.join maximumRange19328 maximumRange19360) (Sweep.Checked.join maximumRange19392 maximumRange19424)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
