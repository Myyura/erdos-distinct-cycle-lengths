module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange70656 : Checked (pieceOK sweep) 70656 70688 :=
  checked_range _ 70656 32 (by decide +kernel)
private theorem signRange70688 : Checked (pieceOK sweep) 70688 70720 :=
  checked_range _ 70688 32 (by decide +kernel)
private theorem signRange70720 : Checked (pieceOK sweep) 70720 70752 :=
  checked_range _ 70720 32 (by decide +kernel)
private theorem signRange70752 : Checked (pieceOK sweep) 70752 70784 :=
  checked_range _ 70752 32 (by decide +kernel)
private theorem signRange70784 : Checked (pieceOK sweep) 70784 70816 :=
  checked_range _ 70784 32 (by decide +kernel)
private theorem signRange70816 : Checked (pieceOK sweep) 70816 70848 :=
  checked_range _ 70816 32 (by decide +kernel)
private theorem signRange70848 : Checked (pieceOK sweep) 70848 70880 :=
  checked_range _ 70848 32 (by decide +kernel)
private theorem signRange70880 : Checked (pieceOK sweep) 70880 70912 :=
  checked_range _ 70880 32 (by decide +kernel)
private theorem signRange70912 : Checked (pieceOK sweep) 70912 70944 :=
  checked_range _ 70912 32 (by decide +kernel)
private theorem signRange70944 : Checked (pieceOK sweep) 70944 70976 :=
  checked_range _ 70944 32 (by decide +kernel)
private theorem signRange70976 : Checked (pieceOK sweep) 70976 71008 :=
  checked_range _ 70976 32 (by decide +kernel)
private theorem signRange71008 : Checked (pieceOK sweep) 71008 71040 :=
  checked_range _ 71008 32 (by decide +kernel)
private theorem signRange71040 : Checked (pieceOK sweep) 71040 71072 :=
  checked_range _ 71040 32 (by decide +kernel)
private theorem signRange71072 : Checked (pieceOK sweep) 71072 71104 :=
  checked_range _ 71072 32 (by decide +kernel)
private theorem signRange71104 : Checked (pieceOK sweep) 71104 71136 :=
  checked_range _ 71104 32 (by decide +kernel)
private theorem signRange71136 : Checked (pieceOK sweep) 71136 71168 :=
  checked_range _ 71136 32 (by decide +kernel)
private theorem signRange71168 : Checked (pieceOK sweep) 71168 71200 :=
  checked_range _ 71168 32 (by decide +kernel)
private theorem signRange71200 : Checked (pieceOK sweep) 71200 71232 :=
  checked_range _ 71200 32 (by decide +kernel)
private theorem signRange71232 : Checked (pieceOK sweep) 71232 71264 :=
  checked_range _ 71232 32 (by decide +kernel)
private theorem signRange71264 : Checked (pieceOK sweep) 71264 71296 :=
  checked_range _ 71264 32 (by decide +kernel)
private theorem signRange71296 : Checked (pieceOK sweep) 71296 71328 :=
  checked_range _ 71296 32 (by decide +kernel)
private theorem signRange71328 : Checked (pieceOK sweep) 71328 71360 :=
  checked_range _ 71328 32 (by decide +kernel)
private theorem signRange71360 : Checked (pieceOK sweep) 71360 71392 :=
  checked_range _ 71360 32 (by decide +kernel)
private theorem signRange71392 : Checked (pieceOK sweep) 71392 71424 :=
  checked_range _ 71392 32 (by decide +kernel)
private theorem signRange71424 : Checked (pieceOK sweep) 71424 71456 :=
  checked_range _ 71424 32 (by decide +kernel)
private theorem signRange71456 : Checked (pieceOK sweep) 71456 71488 :=
  checked_range _ 71456 32 (by decide +kernel)
private theorem signRange71488 : Checked (pieceOK sweep) 71488 71520 :=
  checked_range _ 71488 32 (by decide +kernel)
private theorem signRange71520 : Checked (pieceOK sweep) 71520 71552 :=
  checked_range _ 71520 32 (by decide +kernel)
private theorem signRange71552 : Checked (pieceOK sweep) 71552 71584 :=
  checked_range _ 71552 32 (by decide +kernel)
private theorem signRange71584 : Checked (pieceOK sweep) 71584 71616 :=
  checked_range _ 71584 32 (by decide +kernel)
private theorem signRange71616 : Checked (pieceOK sweep) 71616 71648 :=
  checked_range _ 71616 32 (by decide +kernel)
private theorem signRange71648 : Checked (pieceOK sweep) 71648 71680 :=
  checked_range _ 71648 32 (by decide +kernel)
theorem signBlock69 : Checked (pieceOK sweep) 70656 71680 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange70656 signRange70688) (Sweep.Checked.join signRange70720 signRange70752)) (Sweep.Checked.join (Sweep.Checked.join signRange70784 signRange70816) (Sweep.Checked.join signRange70848 signRange70880))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange70912 signRange70944) (Sweep.Checked.join signRange70976 signRange71008)) (Sweep.Checked.join (Sweep.Checked.join signRange71040 signRange71072) (Sweep.Checked.join signRange71104 signRange71136)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange71168 signRange71200) (Sweep.Checked.join signRange71232 signRange71264)) (Sweep.Checked.join (Sweep.Checked.join signRange71296 signRange71328) (Sweep.Checked.join signRange71360 signRange71392))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange71424 signRange71456) (Sweep.Checked.join signRange71488 signRange71520)) (Sweep.Checked.join (Sweep.Checked.join signRange71552 signRange71584) (Sweep.Checked.join signRange71616 signRange71648)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
