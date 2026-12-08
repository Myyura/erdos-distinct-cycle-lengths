module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange81920 : Checked (pieceOK sweep) 81920 81952 :=
  checked_range _ 81920 32 (by decide +kernel)
private theorem signRange81952 : Checked (pieceOK sweep) 81952 81984 :=
  checked_range _ 81952 32 (by decide +kernel)
private theorem signRange81984 : Checked (pieceOK sweep) 81984 82016 :=
  checked_range _ 81984 32 (by decide +kernel)
private theorem signRange82016 : Checked (pieceOK sweep) 82016 82048 :=
  checked_range _ 82016 32 (by decide +kernel)
private theorem signRange82048 : Checked (pieceOK sweep) 82048 82080 :=
  checked_range _ 82048 32 (by decide +kernel)
private theorem signRange82080 : Checked (pieceOK sweep) 82080 82112 :=
  checked_range _ 82080 32 (by decide +kernel)
private theorem signRange82112 : Checked (pieceOK sweep) 82112 82144 :=
  checked_range _ 82112 32 (by decide +kernel)
private theorem signRange82144 : Checked (pieceOK sweep) 82144 82176 :=
  checked_range _ 82144 32 (by decide +kernel)
private theorem signRange82176 : Checked (pieceOK sweep) 82176 82208 :=
  checked_range _ 82176 32 (by decide +kernel)
private theorem signRange82208 : Checked (pieceOK sweep) 82208 82240 :=
  checked_range _ 82208 32 (by decide +kernel)
private theorem signRange82240 : Checked (pieceOK sweep) 82240 82272 :=
  checked_range _ 82240 32 (by decide +kernel)
private theorem signRange82272 : Checked (pieceOK sweep) 82272 82304 :=
  checked_range _ 82272 32 (by decide +kernel)
private theorem signRange82304 : Checked (pieceOK sweep) 82304 82336 :=
  checked_range _ 82304 32 (by decide +kernel)
private theorem signRange82336 : Checked (pieceOK sweep) 82336 82368 :=
  checked_range _ 82336 32 (by decide +kernel)
private theorem signRange82368 : Checked (pieceOK sweep) 82368 82400 :=
  checked_range _ 82368 32 (by decide +kernel)
private theorem signRange82400 : Checked (pieceOK sweep) 82400 82432 :=
  checked_range _ 82400 32 (by decide +kernel)
private theorem signRange82432 : Checked (pieceOK sweep) 82432 82464 :=
  checked_range _ 82432 32 (by decide +kernel)
private theorem signRange82464 : Checked (pieceOK sweep) 82464 82496 :=
  checked_range _ 82464 32 (by decide +kernel)
private theorem signRange82496 : Checked (pieceOK sweep) 82496 82528 :=
  checked_range _ 82496 32 (by decide +kernel)
private theorem signRange82528 : Checked (pieceOK sweep) 82528 82560 :=
  checked_range _ 82528 32 (by decide +kernel)
private theorem signRange82560 : Checked (pieceOK sweep) 82560 82592 :=
  checked_range _ 82560 32 (by decide +kernel)
private theorem signRange82592 : Checked (pieceOK sweep) 82592 82624 :=
  checked_range _ 82592 32 (by decide +kernel)
private theorem signRange82624 : Checked (pieceOK sweep) 82624 82656 :=
  checked_range _ 82624 32 (by decide +kernel)
private theorem signRange82656 : Checked (pieceOK sweep) 82656 82688 :=
  checked_range _ 82656 32 (by decide +kernel)
private theorem signRange82688 : Checked (pieceOK sweep) 82688 82720 :=
  checked_range _ 82688 32 (by decide +kernel)
private theorem signRange82720 : Checked (pieceOK sweep) 82720 82752 :=
  checked_range _ 82720 32 (by decide +kernel)
private theorem signRange82752 : Checked (pieceOK sweep) 82752 82784 :=
  checked_range _ 82752 32 (by decide +kernel)
private theorem signRange82784 : Checked (pieceOK sweep) 82784 82816 :=
  checked_range _ 82784 32 (by decide +kernel)
private theorem signRange82816 : Checked (pieceOK sweep) 82816 82848 :=
  checked_range _ 82816 32 (by decide +kernel)
private theorem signRange82848 : Checked (pieceOK sweep) 82848 82880 :=
  checked_range _ 82848 32 (by decide +kernel)
private theorem signRange82880 : Checked (pieceOK sweep) 82880 82912 :=
  checked_range _ 82880 32 (by decide +kernel)
private theorem signRange82912 : Checked (pieceOK sweep) 82912 82944 :=
  checked_range _ 82912 32 (by decide +kernel)
theorem signBlock80 : Checked (pieceOK sweep) 81920 82944 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange81920 signRange81952) (Sweep.Checked.join signRange81984 signRange82016)) (Sweep.Checked.join (Sweep.Checked.join signRange82048 signRange82080) (Sweep.Checked.join signRange82112 signRange82144))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange82176 signRange82208) (Sweep.Checked.join signRange82240 signRange82272)) (Sweep.Checked.join (Sweep.Checked.join signRange82304 signRange82336) (Sweep.Checked.join signRange82368 signRange82400)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange82432 signRange82464) (Sweep.Checked.join signRange82496 signRange82528)) (Sweep.Checked.join (Sweep.Checked.join signRange82560 signRange82592) (Sweep.Checked.join signRange82624 signRange82656))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange82688 signRange82720) (Sweep.Checked.join signRange82752 signRange82784)) (Sweep.Checked.join (Sweep.Checked.join signRange82816 signRange82848) (Sweep.Checked.join signRange82880 signRange82912)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
