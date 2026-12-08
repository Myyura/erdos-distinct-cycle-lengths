module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange22528 : Checked (rawOK sweep capLookup) 22528 22560 :=
  checked_range _ 22528 32 (by decide +kernel)
private theorem maximumRange22560 : Checked (rawOK sweep capLookup) 22560 22592 :=
  checked_range _ 22560 32 (by decide +kernel)
private theorem maximumRange22592 : Checked (rawOK sweep capLookup) 22592 22624 :=
  checked_range _ 22592 32 (by decide +kernel)
private theorem maximumRange22624 : Checked (rawOK sweep capLookup) 22624 22656 :=
  checked_range _ 22624 32 (by decide +kernel)
private theorem maximumRange22656 : Checked (rawOK sweep capLookup) 22656 22688 :=
  checked_range _ 22656 32 (by decide +kernel)
private theorem maximumRange22688 : Checked (rawOK sweep capLookup) 22688 22720 :=
  checked_range _ 22688 32 (by decide +kernel)
private theorem maximumRange22720 : Checked (rawOK sweep capLookup) 22720 22752 :=
  checked_range _ 22720 32 (by decide +kernel)
private theorem maximumRange22752 : Checked (rawOK sweep capLookup) 22752 22784 :=
  checked_range _ 22752 32 (by decide +kernel)
private theorem maximumRange22784 : Checked (rawOK sweep capLookup) 22784 22816 :=
  checked_range _ 22784 32 (by decide +kernel)
private theorem maximumRange22816 : Checked (rawOK sweep capLookup) 22816 22848 :=
  checked_range _ 22816 32 (by decide +kernel)
private theorem maximumRange22848 : Checked (rawOK sweep capLookup) 22848 22880 :=
  checked_range _ 22848 32 (by decide +kernel)
private theorem maximumRange22880 : Checked (rawOK sweep capLookup) 22880 22912 :=
  checked_range _ 22880 32 (by decide +kernel)
private theorem maximumRange22912 : Checked (rawOK sweep capLookup) 22912 22944 :=
  checked_range _ 22912 32 (by decide +kernel)
private theorem maximumRange22944 : Checked (rawOK sweep capLookup) 22944 22976 :=
  checked_range _ 22944 32 (by decide +kernel)
private theorem maximumRange22976 : Checked (rawOK sweep capLookup) 22976 23008 :=
  checked_range _ 22976 32 (by decide +kernel)
private theorem maximumRange23008 : Checked (rawOK sweep capLookup) 23008 23040 :=
  checked_range _ 23008 32 (by decide +kernel)
private theorem maximumRange23040 : Checked (rawOK sweep capLookup) 23040 23072 :=
  checked_range _ 23040 32 (by decide +kernel)
private theorem maximumRange23072 : Checked (rawOK sweep capLookup) 23072 23104 :=
  checked_range _ 23072 32 (by decide +kernel)
private theorem maximumRange23104 : Checked (rawOK sweep capLookup) 23104 23136 :=
  checked_range _ 23104 32 (by decide +kernel)
private theorem maximumRange23136 : Checked (rawOK sweep capLookup) 23136 23168 :=
  checked_range _ 23136 32 (by decide +kernel)
private theorem maximumRange23168 : Checked (rawOK sweep capLookup) 23168 23200 :=
  checked_range _ 23168 32 (by decide +kernel)
private theorem maximumRange23200 : Checked (rawOK sweep capLookup) 23200 23232 :=
  checked_range _ 23200 32 (by decide +kernel)
private theorem maximumRange23232 : Checked (rawOK sweep capLookup) 23232 23264 :=
  checked_range _ 23232 32 (by decide +kernel)
private theorem maximumRange23264 : Checked (rawOK sweep capLookup) 23264 23296 :=
  checked_range _ 23264 32 (by decide +kernel)
private theorem maximumRange23296 : Checked (rawOK sweep capLookup) 23296 23328 :=
  checked_range _ 23296 32 (by decide +kernel)
private theorem maximumRange23328 : Checked (rawOK sweep capLookup) 23328 23360 :=
  checked_range _ 23328 32 (by decide +kernel)
private theorem maximumRange23360 : Checked (rawOK sweep capLookup) 23360 23392 :=
  checked_range _ 23360 32 (by decide +kernel)
private theorem maximumRange23392 : Checked (rawOK sweep capLookup) 23392 23424 :=
  checked_range _ 23392 32 (by decide +kernel)
private theorem maximumRange23424 : Checked (rawOK sweep capLookup) 23424 23456 :=
  checked_range _ 23424 32 (by decide +kernel)
private theorem maximumRange23456 : Checked (rawOK sweep capLookup) 23456 23488 :=
  checked_range _ 23456 32 (by decide +kernel)
private theorem maximumRange23488 : Checked (rawOK sweep capLookup) 23488 23520 :=
  checked_range _ 23488 32 (by decide +kernel)
private theorem maximumRange23520 : Checked (rawOK sweep capLookup) 23520 23552 :=
  checked_range _ 23520 32 (by decide +kernel)
theorem maximum22 : Checked (rawOK sweep capLookup) 22528 23552 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange22528 maximumRange22560) (Sweep.Checked.join maximumRange22592 maximumRange22624)) (Sweep.Checked.join (Sweep.Checked.join maximumRange22656 maximumRange22688) (Sweep.Checked.join maximumRange22720 maximumRange22752))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange22784 maximumRange22816) (Sweep.Checked.join maximumRange22848 maximumRange22880)) (Sweep.Checked.join (Sweep.Checked.join maximumRange22912 maximumRange22944) (Sweep.Checked.join maximumRange22976 maximumRange23008)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange23040 maximumRange23072) (Sweep.Checked.join maximumRange23104 maximumRange23136)) (Sweep.Checked.join (Sweep.Checked.join maximumRange23168 maximumRange23200) (Sweep.Checked.join maximumRange23232 maximumRange23264))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange23296 maximumRange23328) (Sweep.Checked.join maximumRange23360 maximumRange23392)) (Sweep.Checked.join (Sweep.Checked.join maximumRange23424 maximumRange23456) (Sweep.Checked.join maximumRange23488 maximumRange23520)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
