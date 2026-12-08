module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange14336 : Checked (rawOK sweep capLookup) 14336 14368 :=
  checked_range _ 14336 32 (by decide +kernel)
private theorem maximumRange14368 : Checked (rawOK sweep capLookup) 14368 14400 :=
  checked_range _ 14368 32 (by decide +kernel)
private theorem maximumRange14400 : Checked (rawOK sweep capLookup) 14400 14432 :=
  checked_range _ 14400 32 (by decide +kernel)
private theorem maximumRange14432 : Checked (rawOK sweep capLookup) 14432 14464 :=
  checked_range _ 14432 32 (by decide +kernel)
private theorem maximumRange14464 : Checked (rawOK sweep capLookup) 14464 14496 :=
  checked_range _ 14464 32 (by decide +kernel)
private theorem maximumRange14496 : Checked (rawOK sweep capLookup) 14496 14528 :=
  checked_range _ 14496 32 (by decide +kernel)
private theorem maximumRange14528 : Checked (rawOK sweep capLookup) 14528 14560 :=
  checked_range _ 14528 32 (by decide +kernel)
private theorem maximumRange14560 : Checked (rawOK sweep capLookup) 14560 14592 :=
  checked_range _ 14560 32 (by decide +kernel)
private theorem maximumRange14592 : Checked (rawOK sweep capLookup) 14592 14624 :=
  checked_range _ 14592 32 (by decide +kernel)
private theorem maximumRange14624 : Checked (rawOK sweep capLookup) 14624 14656 :=
  checked_range _ 14624 32 (by decide +kernel)
private theorem maximumRange14656 : Checked (rawOK sweep capLookup) 14656 14688 :=
  checked_range _ 14656 32 (by decide +kernel)
private theorem maximumRange14688 : Checked (rawOK sweep capLookup) 14688 14720 :=
  checked_range _ 14688 32 (by decide +kernel)
private theorem maximumRange14720 : Checked (rawOK sweep capLookup) 14720 14752 :=
  checked_range _ 14720 32 (by decide +kernel)
private theorem maximumRange14752 : Checked (rawOK sweep capLookup) 14752 14784 :=
  checked_range _ 14752 32 (by decide +kernel)
private theorem maximumRange14784 : Checked (rawOK sweep capLookup) 14784 14816 :=
  checked_range _ 14784 32 (by decide +kernel)
private theorem maximumRange14816 : Checked (rawOK sweep capLookup) 14816 14848 :=
  checked_range _ 14816 32 (by decide +kernel)
private theorem maximumRange14848 : Checked (rawOK sweep capLookup) 14848 14880 :=
  checked_range _ 14848 32 (by decide +kernel)
private theorem maximumRange14880 : Checked (rawOK sweep capLookup) 14880 14912 :=
  checked_range _ 14880 32 (by decide +kernel)
private theorem maximumRange14912 : Checked (rawOK sweep capLookup) 14912 14944 :=
  checked_range _ 14912 32 (by decide +kernel)
private theorem maximumRange14944 : Checked (rawOK sweep capLookup) 14944 14976 :=
  checked_range _ 14944 32 (by decide +kernel)
private theorem maximumRange14976 : Checked (rawOK sweep capLookup) 14976 15008 :=
  checked_range _ 14976 32 (by decide +kernel)
private theorem maximumRange15008 : Checked (rawOK sweep capLookup) 15008 15040 :=
  checked_range _ 15008 32 (by decide +kernel)
private theorem maximumRange15040 : Checked (rawOK sweep capLookup) 15040 15072 :=
  checked_range _ 15040 32 (by decide +kernel)
private theorem maximumRange15072 : Checked (rawOK sweep capLookup) 15072 15104 :=
  checked_range _ 15072 32 (by decide +kernel)
private theorem maximumRange15104 : Checked (rawOK sweep capLookup) 15104 15136 :=
  checked_range _ 15104 32 (by decide +kernel)
private theorem maximumRange15136 : Checked (rawOK sweep capLookup) 15136 15168 :=
  checked_range _ 15136 32 (by decide +kernel)
private theorem maximumRange15168 : Checked (rawOK sweep capLookup) 15168 15200 :=
  checked_range _ 15168 32 (by decide +kernel)
private theorem maximumRange15200 : Checked (rawOK sweep capLookup) 15200 15232 :=
  checked_range _ 15200 32 (by decide +kernel)
private theorem maximumRange15232 : Checked (rawOK sweep capLookup) 15232 15264 :=
  checked_range _ 15232 32 (by decide +kernel)
private theorem maximumRange15264 : Checked (rawOK sweep capLookup) 15264 15296 :=
  checked_range _ 15264 32 (by decide +kernel)
private theorem maximumRange15296 : Checked (rawOK sweep capLookup) 15296 15328 :=
  checked_range _ 15296 32 (by decide +kernel)
private theorem maximumRange15328 : Checked (rawOK sweep capLookup) 15328 15360 :=
  checked_range _ 15328 32 (by decide +kernel)
theorem maximum14 : Checked (rawOK sweep capLookup) 14336 15360 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange14336 maximumRange14368) (Sweep.Checked.join maximumRange14400 maximumRange14432)) (Sweep.Checked.join (Sweep.Checked.join maximumRange14464 maximumRange14496) (Sweep.Checked.join maximumRange14528 maximumRange14560))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange14592 maximumRange14624) (Sweep.Checked.join maximumRange14656 maximumRange14688)) (Sweep.Checked.join (Sweep.Checked.join maximumRange14720 maximumRange14752) (Sweep.Checked.join maximumRange14784 maximumRange14816)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange14848 maximumRange14880) (Sweep.Checked.join maximumRange14912 maximumRange14944)) (Sweep.Checked.join (Sweep.Checked.join maximumRange14976 maximumRange15008) (Sweep.Checked.join maximumRange15040 maximumRange15072))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange15104 maximumRange15136) (Sweep.Checked.join maximumRange15168 maximumRange15200)) (Sweep.Checked.join (Sweep.Checked.join maximumRange15232 maximumRange15264) (Sweep.Checked.join maximumRange15296 maximumRange15328)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
