module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange36864 : Checked (pieceOK sweep) 36864 36896 :=
  checked_range _ 36864 32 (by decide +kernel)
private theorem signRange36896 : Checked (pieceOK sweep) 36896 36928 :=
  checked_range _ 36896 32 (by decide +kernel)
private theorem signRange36928 : Checked (pieceOK sweep) 36928 36960 :=
  checked_range _ 36928 32 (by decide +kernel)
private theorem signRange36960 : Checked (pieceOK sweep) 36960 36992 :=
  checked_range _ 36960 32 (by decide +kernel)
private theorem signRange36992 : Checked (pieceOK sweep) 36992 37024 :=
  checked_range _ 36992 32 (by decide +kernel)
private theorem signRange37024 : Checked (pieceOK sweep) 37024 37056 :=
  checked_range _ 37024 32 (by decide +kernel)
private theorem signRange37056 : Checked (pieceOK sweep) 37056 37088 :=
  checked_range _ 37056 32 (by decide +kernel)
private theorem signRange37088 : Checked (pieceOK sweep) 37088 37120 :=
  checked_range _ 37088 32 (by decide +kernel)
private theorem signRange37120 : Checked (pieceOK sweep) 37120 37152 :=
  checked_range _ 37120 32 (by decide +kernel)
private theorem signRange37152 : Checked (pieceOK sweep) 37152 37184 :=
  checked_range _ 37152 32 (by decide +kernel)
private theorem signRange37184 : Checked (pieceOK sweep) 37184 37216 :=
  checked_range _ 37184 32 (by decide +kernel)
private theorem signRange37216 : Checked (pieceOK sweep) 37216 37248 :=
  checked_range _ 37216 32 (by decide +kernel)
private theorem signRange37248 : Checked (pieceOK sweep) 37248 37280 :=
  checked_range _ 37248 32 (by decide +kernel)
private theorem signRange37280 : Checked (pieceOK sweep) 37280 37312 :=
  checked_range _ 37280 32 (by decide +kernel)
private theorem signRange37312 : Checked (pieceOK sweep) 37312 37344 :=
  checked_range _ 37312 32 (by decide +kernel)
private theorem signRange37344 : Checked (pieceOK sweep) 37344 37376 :=
  checked_range _ 37344 32 (by decide +kernel)
private theorem signRange37376 : Checked (pieceOK sweep) 37376 37408 :=
  checked_range _ 37376 32 (by decide +kernel)
private theorem signRange37408 : Checked (pieceOK sweep) 37408 37440 :=
  checked_range _ 37408 32 (by decide +kernel)
private theorem signRange37440 : Checked (pieceOK sweep) 37440 37472 :=
  checked_range _ 37440 32 (by decide +kernel)
private theorem signRange37472 : Checked (pieceOK sweep) 37472 37504 :=
  checked_range _ 37472 32 (by decide +kernel)
private theorem signRange37504 : Checked (pieceOK sweep) 37504 37536 :=
  checked_range _ 37504 32 (by decide +kernel)
private theorem signRange37536 : Checked (pieceOK sweep) 37536 37568 :=
  checked_range _ 37536 32 (by decide +kernel)
private theorem signRange37568 : Checked (pieceOK sweep) 37568 37600 :=
  checked_range _ 37568 32 (by decide +kernel)
private theorem signRange37600 : Checked (pieceOK sweep) 37600 37632 :=
  checked_range _ 37600 32 (by decide +kernel)
private theorem signRange37632 : Checked (pieceOK sweep) 37632 37664 :=
  checked_range _ 37632 32 (by decide +kernel)
private theorem signRange37664 : Checked (pieceOK sweep) 37664 37696 :=
  checked_range _ 37664 32 (by decide +kernel)
private theorem signRange37696 : Checked (pieceOK sweep) 37696 37728 :=
  checked_range _ 37696 32 (by decide +kernel)
private theorem signRange37728 : Checked (pieceOK sweep) 37728 37760 :=
  checked_range _ 37728 32 (by decide +kernel)
private theorem signRange37760 : Checked (pieceOK sweep) 37760 37792 :=
  checked_range _ 37760 32 (by decide +kernel)
private theorem signRange37792 : Checked (pieceOK sweep) 37792 37824 :=
  checked_range _ 37792 32 (by decide +kernel)
private theorem signRange37824 : Checked (pieceOK sweep) 37824 37856 :=
  checked_range _ 37824 32 (by decide +kernel)
private theorem signRange37856 : Checked (pieceOK sweep) 37856 37888 :=
  checked_range _ 37856 32 (by decide +kernel)
theorem signBlock36 : Checked (pieceOK sweep) 36864 37888 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange36864 signRange36896) (Sweep.Checked.join signRange36928 signRange36960)) (Sweep.Checked.join (Sweep.Checked.join signRange36992 signRange37024) (Sweep.Checked.join signRange37056 signRange37088))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange37120 signRange37152) (Sweep.Checked.join signRange37184 signRange37216)) (Sweep.Checked.join (Sweep.Checked.join signRange37248 signRange37280) (Sweep.Checked.join signRange37312 signRange37344)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange37376 signRange37408) (Sweep.Checked.join signRange37440 signRange37472)) (Sweep.Checked.join (Sweep.Checked.join signRange37504 signRange37536) (Sweep.Checked.join signRange37568 signRange37600))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange37632 signRange37664) (Sweep.Checked.join signRange37696 signRange37728)) (Sweep.Checked.join (Sweep.Checked.join signRange37760 signRange37792) (Sweep.Checked.join signRange37824 signRange37856)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
