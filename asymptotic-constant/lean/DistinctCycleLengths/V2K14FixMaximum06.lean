module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange6144 : Checked (rawOK sweep capLookup) 6144 6176 :=
  checked_range _ 6144 32 (by decide +kernel)
private theorem maximumRange6176 : Checked (rawOK sweep capLookup) 6176 6208 :=
  checked_range _ 6176 32 (by decide +kernel)
private theorem maximumRange6208 : Checked (rawOK sweep capLookup) 6208 6240 :=
  checked_range _ 6208 32 (by decide +kernel)
private theorem maximumRange6240 : Checked (rawOK sweep capLookup) 6240 6272 :=
  checked_range _ 6240 32 (by decide +kernel)
private theorem maximumRange6272 : Checked (rawOK sweep capLookup) 6272 6304 :=
  checked_range _ 6272 32 (by decide +kernel)
private theorem maximumRange6304 : Checked (rawOK sweep capLookup) 6304 6336 :=
  checked_range _ 6304 32 (by decide +kernel)
private theorem maximumRange6336 : Checked (rawOK sweep capLookup) 6336 6368 :=
  checked_range _ 6336 32 (by decide +kernel)
private theorem maximumRange6368 : Checked (rawOK sweep capLookup) 6368 6400 :=
  checked_range _ 6368 32 (by decide +kernel)
private theorem maximumRange6400 : Checked (rawOK sweep capLookup) 6400 6432 :=
  checked_range _ 6400 32 (by decide +kernel)
private theorem maximumRange6432 : Checked (rawOK sweep capLookup) 6432 6464 :=
  checked_range _ 6432 32 (by decide +kernel)
private theorem maximumRange6464 : Checked (rawOK sweep capLookup) 6464 6496 :=
  checked_range _ 6464 32 (by decide +kernel)
private theorem maximumRange6496 : Checked (rawOK sweep capLookup) 6496 6528 :=
  checked_range _ 6496 32 (by decide +kernel)
private theorem maximumRange6528 : Checked (rawOK sweep capLookup) 6528 6560 :=
  checked_range _ 6528 32 (by decide +kernel)
private theorem maximumRange6560 : Checked (rawOK sweep capLookup) 6560 6592 :=
  checked_range _ 6560 32 (by decide +kernel)
private theorem maximumRange6592 : Checked (rawOK sweep capLookup) 6592 6624 :=
  checked_range _ 6592 32 (by decide +kernel)
private theorem maximumRange6624 : Checked (rawOK sweep capLookup) 6624 6656 :=
  checked_range _ 6624 32 (by decide +kernel)
private theorem maximumRange6656 : Checked (rawOK sweep capLookup) 6656 6688 :=
  checked_range _ 6656 32 (by decide +kernel)
private theorem maximumRange6688 : Checked (rawOK sweep capLookup) 6688 6720 :=
  checked_range _ 6688 32 (by decide +kernel)
private theorem maximumRange6720 : Checked (rawOK sweep capLookup) 6720 6752 :=
  checked_range _ 6720 32 (by decide +kernel)
private theorem maximumRange6752 : Checked (rawOK sweep capLookup) 6752 6784 :=
  checked_range _ 6752 32 (by decide +kernel)
private theorem maximumRange6784 : Checked (rawOK sweep capLookup) 6784 6816 :=
  checked_range _ 6784 32 (by decide +kernel)
private theorem maximumRange6816 : Checked (rawOK sweep capLookup) 6816 6848 :=
  checked_range _ 6816 32 (by decide +kernel)
private theorem maximumRange6848 : Checked (rawOK sweep capLookup) 6848 6880 :=
  checked_range _ 6848 32 (by decide +kernel)
private theorem maximumRange6880 : Checked (rawOK sweep capLookup) 6880 6912 :=
  checked_range _ 6880 32 (by decide +kernel)
private theorem maximumRange6912 : Checked (rawOK sweep capLookup) 6912 6944 :=
  checked_range _ 6912 32 (by decide +kernel)
private theorem maximumRange6944 : Checked (rawOK sweep capLookup) 6944 6976 :=
  checked_range _ 6944 32 (by decide +kernel)
private theorem maximumRange6976 : Checked (rawOK sweep capLookup) 6976 7008 :=
  checked_range _ 6976 32 (by decide +kernel)
private theorem maximumRange7008 : Checked (rawOK sweep capLookup) 7008 7040 :=
  checked_range _ 7008 32 (by decide +kernel)
private theorem maximumRange7040 : Checked (rawOK sweep capLookup) 7040 7072 :=
  checked_range _ 7040 32 (by decide +kernel)
private theorem maximumRange7072 : Checked (rawOK sweep capLookup) 7072 7104 :=
  checked_range _ 7072 32 (by decide +kernel)
private theorem maximumRange7104 : Checked (rawOK sweep capLookup) 7104 7136 :=
  checked_range _ 7104 32 (by decide +kernel)
private theorem maximumRange7136 : Checked (rawOK sweep capLookup) 7136 7168 :=
  checked_range _ 7136 32 (by decide +kernel)
theorem maximum6 : Checked (rawOK sweep capLookup) 6144 7168 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange6144 maximumRange6176) (Sweep.Checked.join maximumRange6208 maximumRange6240)) (Sweep.Checked.join (Sweep.Checked.join maximumRange6272 maximumRange6304) (Sweep.Checked.join maximumRange6336 maximumRange6368))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange6400 maximumRange6432) (Sweep.Checked.join maximumRange6464 maximumRange6496)) (Sweep.Checked.join (Sweep.Checked.join maximumRange6528 maximumRange6560) (Sweep.Checked.join maximumRange6592 maximumRange6624)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange6656 maximumRange6688) (Sweep.Checked.join maximumRange6720 maximumRange6752)) (Sweep.Checked.join (Sweep.Checked.join maximumRange6784 maximumRange6816) (Sweep.Checked.join maximumRange6848 maximumRange6880))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange6912 maximumRange6944) (Sweep.Checked.join maximumRange6976 maximumRange7008)) (Sweep.Checked.join (Sweep.Checked.join maximumRange7040 maximumRange7072) (Sweep.Checked.join maximumRange7104 maximumRange7136)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
