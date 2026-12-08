module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange22528 : Checked (pieceOK sweep) 22528 22560 :=
  checked_range _ 22528 32 (by decide +kernel)
private theorem signRange22560 : Checked (pieceOK sweep) 22560 22592 :=
  checked_range _ 22560 32 (by decide +kernel)
private theorem signRange22592 : Checked (pieceOK sweep) 22592 22624 :=
  checked_range _ 22592 32 (by decide +kernel)
private theorem signRange22624 : Checked (pieceOK sweep) 22624 22656 :=
  checked_range _ 22624 32 (by decide +kernel)
private theorem signRange22656 : Checked (pieceOK sweep) 22656 22688 :=
  checked_range _ 22656 32 (by decide +kernel)
private theorem signRange22688 : Checked (pieceOK sweep) 22688 22720 :=
  checked_range _ 22688 32 (by decide +kernel)
private theorem signRange22720 : Checked (pieceOK sweep) 22720 22752 :=
  checked_range _ 22720 32 (by decide +kernel)
private theorem signRange22752 : Checked (pieceOK sweep) 22752 22784 :=
  checked_range _ 22752 32 (by decide +kernel)
private theorem signRange22784 : Checked (pieceOK sweep) 22784 22816 :=
  checked_range _ 22784 32 (by decide +kernel)
private theorem signRange22816 : Checked (pieceOK sweep) 22816 22848 :=
  checked_range _ 22816 32 (by decide +kernel)
private theorem signRange22848 : Checked (pieceOK sweep) 22848 22880 :=
  checked_range _ 22848 32 (by decide +kernel)
private theorem signRange22880 : Checked (pieceOK sweep) 22880 22912 :=
  checked_range _ 22880 32 (by decide +kernel)
private theorem signRange22912 : Checked (pieceOK sweep) 22912 22944 :=
  checked_range _ 22912 32 (by decide +kernel)
private theorem signRange22944 : Checked (pieceOK sweep) 22944 22976 :=
  checked_range _ 22944 32 (by decide +kernel)
private theorem signRange22976 : Checked (pieceOK sweep) 22976 23008 :=
  checked_range _ 22976 32 (by decide +kernel)
private theorem signRange23008 : Checked (pieceOK sweep) 23008 23040 :=
  checked_range _ 23008 32 (by decide +kernel)
private theorem signRange23040 : Checked (pieceOK sweep) 23040 23072 :=
  checked_range _ 23040 32 (by decide +kernel)
private theorem signRange23072 : Checked (pieceOK sweep) 23072 23104 :=
  checked_range _ 23072 32 (by decide +kernel)
private theorem signRange23104 : Checked (pieceOK sweep) 23104 23136 :=
  checked_range _ 23104 32 (by decide +kernel)
private theorem signRange23136 : Checked (pieceOK sweep) 23136 23168 :=
  checked_range _ 23136 32 (by decide +kernel)
private theorem signRange23168 : Checked (pieceOK sweep) 23168 23200 :=
  checked_range _ 23168 32 (by decide +kernel)
private theorem signRange23200 : Checked (pieceOK sweep) 23200 23232 :=
  checked_range _ 23200 32 (by decide +kernel)
private theorem signRange23232 : Checked (pieceOK sweep) 23232 23264 :=
  checked_range _ 23232 32 (by decide +kernel)
private theorem signRange23264 : Checked (pieceOK sweep) 23264 23296 :=
  checked_range _ 23264 32 (by decide +kernel)
private theorem signRange23296 : Checked (pieceOK sweep) 23296 23328 :=
  checked_range _ 23296 32 (by decide +kernel)
private theorem signRange23328 : Checked (pieceOK sweep) 23328 23360 :=
  checked_range _ 23328 32 (by decide +kernel)
private theorem signRange23360 : Checked (pieceOK sweep) 23360 23392 :=
  checked_range _ 23360 32 (by decide +kernel)
private theorem signRange23392 : Checked (pieceOK sweep) 23392 23424 :=
  checked_range _ 23392 32 (by decide +kernel)
private theorem signRange23424 : Checked (pieceOK sweep) 23424 23456 :=
  checked_range _ 23424 32 (by decide +kernel)
private theorem signRange23456 : Checked (pieceOK sweep) 23456 23488 :=
  checked_range _ 23456 32 (by decide +kernel)
private theorem signRange23488 : Checked (pieceOK sweep) 23488 23520 :=
  checked_range _ 23488 32 (by decide +kernel)
private theorem signRange23520 : Checked (pieceOK sweep) 23520 23552 :=
  checked_range _ 23520 32 (by decide +kernel)
theorem signBlock22 : Checked (pieceOK sweep) 22528 23552 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange22528 signRange22560) (Sweep.Checked.join signRange22592 signRange22624)) (Sweep.Checked.join (Sweep.Checked.join signRange22656 signRange22688) (Sweep.Checked.join signRange22720 signRange22752))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange22784 signRange22816) (Sweep.Checked.join signRange22848 signRange22880)) (Sweep.Checked.join (Sweep.Checked.join signRange22912 signRange22944) (Sweep.Checked.join signRange22976 signRange23008)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange23040 signRange23072) (Sweep.Checked.join signRange23104 signRange23136)) (Sweep.Checked.join (Sweep.Checked.join signRange23168 signRange23200) (Sweep.Checked.join signRange23232 signRange23264))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange23296 signRange23328) (Sweep.Checked.join signRange23360 signRange23392)) (Sweep.Checked.join (Sweep.Checked.join signRange23424 signRange23456) (Sweep.Checked.join signRange23488 signRange23520)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
