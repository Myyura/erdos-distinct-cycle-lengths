module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange58368 : Checked (pieceOK sweep) 58368 58400 :=
  checked_range _ 58368 32 (by decide +kernel)
private theorem signRange58400 : Checked (pieceOK sweep) 58400 58432 :=
  checked_range _ 58400 32 (by decide +kernel)
private theorem signRange58432 : Checked (pieceOK sweep) 58432 58464 :=
  checked_range _ 58432 32 (by decide +kernel)
private theorem signRange58464 : Checked (pieceOK sweep) 58464 58496 :=
  checked_range _ 58464 32 (by decide +kernel)
private theorem signRange58496 : Checked (pieceOK sweep) 58496 58528 :=
  checked_range _ 58496 32 (by decide +kernel)
private theorem signRange58528 : Checked (pieceOK sweep) 58528 58560 :=
  checked_range _ 58528 32 (by decide +kernel)
private theorem signRange58560 : Checked (pieceOK sweep) 58560 58592 :=
  checked_range _ 58560 32 (by decide +kernel)
private theorem signRange58592 : Checked (pieceOK sweep) 58592 58624 :=
  checked_range _ 58592 32 (by decide +kernel)
private theorem signRange58624 : Checked (pieceOK sweep) 58624 58656 :=
  checked_range _ 58624 32 (by decide +kernel)
private theorem signRange58656 : Checked (pieceOK sweep) 58656 58688 :=
  checked_range _ 58656 32 (by decide +kernel)
private theorem signRange58688 : Checked (pieceOK sweep) 58688 58720 :=
  checked_range _ 58688 32 (by decide +kernel)
private theorem signRange58720 : Checked (pieceOK sweep) 58720 58752 :=
  checked_range _ 58720 32 (by decide +kernel)
private theorem signRange58752 : Checked (pieceOK sweep) 58752 58784 :=
  checked_range _ 58752 32 (by decide +kernel)
private theorem signRange58784 : Checked (pieceOK sweep) 58784 58816 :=
  checked_range _ 58784 32 (by decide +kernel)
private theorem signRange58816 : Checked (pieceOK sweep) 58816 58848 :=
  checked_range _ 58816 32 (by decide +kernel)
private theorem signRange58848 : Checked (pieceOK sweep) 58848 58880 :=
  checked_range _ 58848 32 (by decide +kernel)
private theorem signRange58880 : Checked (pieceOK sweep) 58880 58912 :=
  checked_range _ 58880 32 (by decide +kernel)
private theorem signRange58912 : Checked (pieceOK sweep) 58912 58944 :=
  checked_range _ 58912 32 (by decide +kernel)
private theorem signRange58944 : Checked (pieceOK sweep) 58944 58976 :=
  checked_range _ 58944 32 (by decide +kernel)
private theorem signRange58976 : Checked (pieceOK sweep) 58976 59008 :=
  checked_range _ 58976 32 (by decide +kernel)
private theorem signRange59008 : Checked (pieceOK sweep) 59008 59040 :=
  checked_range _ 59008 32 (by decide +kernel)
private theorem signRange59040 : Checked (pieceOK sweep) 59040 59072 :=
  checked_range _ 59040 32 (by decide +kernel)
private theorem signRange59072 : Checked (pieceOK sweep) 59072 59104 :=
  checked_range _ 59072 32 (by decide +kernel)
private theorem signRange59104 : Checked (pieceOK sweep) 59104 59136 :=
  checked_range _ 59104 32 (by decide +kernel)
private theorem signRange59136 : Checked (pieceOK sweep) 59136 59168 :=
  checked_range _ 59136 32 (by decide +kernel)
private theorem signRange59168 : Checked (pieceOK sweep) 59168 59200 :=
  checked_range _ 59168 32 (by decide +kernel)
private theorem signRange59200 : Checked (pieceOK sweep) 59200 59232 :=
  checked_range _ 59200 32 (by decide +kernel)
private theorem signRange59232 : Checked (pieceOK sweep) 59232 59264 :=
  checked_range _ 59232 32 (by decide +kernel)
private theorem signRange59264 : Checked (pieceOK sweep) 59264 59296 :=
  checked_range _ 59264 32 (by decide +kernel)
private theorem signRange59296 : Checked (pieceOK sweep) 59296 59328 :=
  checked_range _ 59296 32 (by decide +kernel)
private theorem signRange59328 : Checked (pieceOK sweep) 59328 59360 :=
  checked_range _ 59328 32 (by decide +kernel)
private theorem signRange59360 : Checked (pieceOK sweep) 59360 59392 :=
  checked_range _ 59360 32 (by decide +kernel)
theorem signBlock57 : Checked (pieceOK sweep) 58368 59392 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange58368 signRange58400) (Sweep.Checked.join signRange58432 signRange58464)) (Sweep.Checked.join (Sweep.Checked.join signRange58496 signRange58528) (Sweep.Checked.join signRange58560 signRange58592))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange58624 signRange58656) (Sweep.Checked.join signRange58688 signRange58720)) (Sweep.Checked.join (Sweep.Checked.join signRange58752 signRange58784) (Sweep.Checked.join signRange58816 signRange58848)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange58880 signRange58912) (Sweep.Checked.join signRange58944 signRange58976)) (Sweep.Checked.join (Sweep.Checked.join signRange59008 signRange59040) (Sweep.Checked.join signRange59072 signRange59104))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange59136 signRange59168) (Sweep.Checked.join signRange59200 signRange59232)) (Sweep.Checked.join (Sweep.Checked.join signRange59264 signRange59296) (Sweep.Checked.join signRange59328 signRange59360)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
