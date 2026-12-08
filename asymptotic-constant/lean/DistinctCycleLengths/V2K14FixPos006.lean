module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange6144 : Checked (pieceOK sweep) 6144 6176 :=
  checked_range _ 6144 32 (by decide +kernel)
private theorem signRange6176 : Checked (pieceOK sweep) 6176 6208 :=
  checked_range _ 6176 32 (by decide +kernel)
private theorem signRange6208 : Checked (pieceOK sweep) 6208 6240 :=
  checked_range _ 6208 32 (by decide +kernel)
private theorem signRange6240 : Checked (pieceOK sweep) 6240 6272 :=
  checked_range _ 6240 32 (by decide +kernel)
private theorem signRange6272 : Checked (pieceOK sweep) 6272 6304 :=
  checked_range _ 6272 32 (by decide +kernel)
private theorem signRange6304 : Checked (pieceOK sweep) 6304 6336 :=
  checked_range _ 6304 32 (by decide +kernel)
private theorem signRange6336 : Checked (pieceOK sweep) 6336 6368 :=
  checked_range _ 6336 32 (by decide +kernel)
private theorem signRange6368 : Checked (pieceOK sweep) 6368 6400 :=
  checked_range _ 6368 32 (by decide +kernel)
private theorem signRange6400 : Checked (pieceOK sweep) 6400 6432 :=
  checked_range _ 6400 32 (by decide +kernel)
private theorem signRange6432 : Checked (pieceOK sweep) 6432 6464 :=
  checked_range _ 6432 32 (by decide +kernel)
private theorem signRange6464 : Checked (pieceOK sweep) 6464 6496 :=
  checked_range _ 6464 32 (by decide +kernel)
private theorem signRange6496 : Checked (pieceOK sweep) 6496 6528 :=
  checked_range _ 6496 32 (by decide +kernel)
private theorem signRange6528 : Checked (pieceOK sweep) 6528 6560 :=
  checked_range _ 6528 32 (by decide +kernel)
private theorem signRange6560 : Checked (pieceOK sweep) 6560 6592 :=
  checked_range _ 6560 32 (by decide +kernel)
private theorem signRange6592 : Checked (pieceOK sweep) 6592 6624 :=
  checked_range _ 6592 32 (by decide +kernel)
private theorem signRange6624 : Checked (pieceOK sweep) 6624 6656 :=
  checked_range _ 6624 32 (by decide +kernel)
private theorem signRange6656 : Checked (pieceOK sweep) 6656 6688 :=
  checked_range _ 6656 32 (by decide +kernel)
private theorem signRange6688 : Checked (pieceOK sweep) 6688 6720 :=
  checked_range _ 6688 32 (by decide +kernel)
private theorem signRange6720 : Checked (pieceOK sweep) 6720 6752 :=
  checked_range _ 6720 32 (by decide +kernel)
private theorem signRange6752 : Checked (pieceOK sweep) 6752 6784 :=
  checked_range _ 6752 32 (by decide +kernel)
private theorem signRange6784 : Checked (pieceOK sweep) 6784 6816 :=
  checked_range _ 6784 32 (by decide +kernel)
private theorem signRange6816 : Checked (pieceOK sweep) 6816 6848 :=
  checked_range _ 6816 32 (by decide +kernel)
private theorem signRange6848 : Checked (pieceOK sweep) 6848 6880 :=
  checked_range _ 6848 32 (by decide +kernel)
private theorem signRange6880 : Checked (pieceOK sweep) 6880 6912 :=
  checked_range _ 6880 32 (by decide +kernel)
private theorem signRange6912 : Checked (pieceOK sweep) 6912 6944 :=
  checked_range _ 6912 32 (by decide +kernel)
private theorem signRange6944 : Checked (pieceOK sweep) 6944 6976 :=
  checked_range _ 6944 32 (by decide +kernel)
private theorem signRange6976 : Checked (pieceOK sweep) 6976 7008 :=
  checked_range _ 6976 32 (by decide +kernel)
private theorem signRange7008 : Checked (pieceOK sweep) 7008 7040 :=
  checked_range _ 7008 32 (by decide +kernel)
private theorem signRange7040 : Checked (pieceOK sweep) 7040 7072 :=
  checked_range _ 7040 32 (by decide +kernel)
private theorem signRange7072 : Checked (pieceOK sweep) 7072 7104 :=
  checked_range _ 7072 32 (by decide +kernel)
private theorem signRange7104 : Checked (pieceOK sweep) 7104 7136 :=
  checked_range _ 7104 32 (by decide +kernel)
private theorem signRange7136 : Checked (pieceOK sweep) 7136 7168 :=
  checked_range _ 7136 32 (by decide +kernel)
theorem signBlock6 : Checked (pieceOK sweep) 6144 7168 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange6144 signRange6176) (Sweep.Checked.join signRange6208 signRange6240)) (Sweep.Checked.join (Sweep.Checked.join signRange6272 signRange6304) (Sweep.Checked.join signRange6336 signRange6368))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange6400 signRange6432) (Sweep.Checked.join signRange6464 signRange6496)) (Sweep.Checked.join (Sweep.Checked.join signRange6528 signRange6560) (Sweep.Checked.join signRange6592 signRange6624)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange6656 signRange6688) (Sweep.Checked.join signRange6720 signRange6752)) (Sweep.Checked.join (Sweep.Checked.join signRange6784 signRange6816) (Sweep.Checked.join signRange6848 signRange6880))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange6912 signRange6944) (Sweep.Checked.join signRange6976 signRange7008)) (Sweep.Checked.join (Sweep.Checked.join signRange7040 signRange7072) (Sweep.Checked.join signRange7104 signRange7136)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
