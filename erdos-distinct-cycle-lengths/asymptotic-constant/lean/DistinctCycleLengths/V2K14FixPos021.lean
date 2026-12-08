module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange21504 : Checked (pieceOK sweep) 21504 21536 :=
  checked_range _ 21504 32 (by decide +kernel)
private theorem signRange21536 : Checked (pieceOK sweep) 21536 21568 :=
  checked_range _ 21536 32 (by decide +kernel)
private theorem signRange21568 : Checked (pieceOK sweep) 21568 21600 :=
  checked_range _ 21568 32 (by decide +kernel)
private theorem signRange21600 : Checked (pieceOK sweep) 21600 21632 :=
  checked_range _ 21600 32 (by decide +kernel)
private theorem signRange21632 : Checked (pieceOK sweep) 21632 21664 :=
  checked_range _ 21632 32 (by decide +kernel)
private theorem signRange21664 : Checked (pieceOK sweep) 21664 21696 :=
  checked_range _ 21664 32 (by decide +kernel)
private theorem signRange21696 : Checked (pieceOK sweep) 21696 21728 :=
  checked_range _ 21696 32 (by decide +kernel)
private theorem signRange21728 : Checked (pieceOK sweep) 21728 21760 :=
  checked_range _ 21728 32 (by decide +kernel)
private theorem signRange21760 : Checked (pieceOK sweep) 21760 21792 :=
  checked_range _ 21760 32 (by decide +kernel)
private theorem signRange21792 : Checked (pieceOK sweep) 21792 21824 :=
  checked_range _ 21792 32 (by decide +kernel)
private theorem signRange21824 : Checked (pieceOK sweep) 21824 21856 :=
  checked_range _ 21824 32 (by decide +kernel)
private theorem signRange21856 : Checked (pieceOK sweep) 21856 21888 :=
  checked_range _ 21856 32 (by decide +kernel)
private theorem signRange21888 : Checked (pieceOK sweep) 21888 21920 :=
  checked_range _ 21888 32 (by decide +kernel)
private theorem signRange21920 : Checked (pieceOK sweep) 21920 21952 :=
  checked_range _ 21920 32 (by decide +kernel)
private theorem signRange21952 : Checked (pieceOK sweep) 21952 21984 :=
  checked_range _ 21952 32 (by decide +kernel)
private theorem signRange21984 : Checked (pieceOK sweep) 21984 22016 :=
  checked_range _ 21984 32 (by decide +kernel)
private theorem signRange22016 : Checked (pieceOK sweep) 22016 22048 :=
  checked_range _ 22016 32 (by decide +kernel)
private theorem signRange22048 : Checked (pieceOK sweep) 22048 22080 :=
  checked_range _ 22048 32 (by decide +kernel)
private theorem signRange22080 : Checked (pieceOK sweep) 22080 22112 :=
  checked_range _ 22080 32 (by decide +kernel)
private theorem signRange22112 : Checked (pieceOK sweep) 22112 22144 :=
  checked_range _ 22112 32 (by decide +kernel)
private theorem signRange22144 : Checked (pieceOK sweep) 22144 22176 :=
  checked_range _ 22144 32 (by decide +kernel)
private theorem signRange22176 : Checked (pieceOK sweep) 22176 22208 :=
  checked_range _ 22176 32 (by decide +kernel)
private theorem signRange22208 : Checked (pieceOK sweep) 22208 22240 :=
  checked_range _ 22208 32 (by decide +kernel)
private theorem signRange22240 : Checked (pieceOK sweep) 22240 22272 :=
  checked_range _ 22240 32 (by decide +kernel)
private theorem signRange22272 : Checked (pieceOK sweep) 22272 22304 :=
  checked_range _ 22272 32 (by decide +kernel)
private theorem signRange22304 : Checked (pieceOK sweep) 22304 22336 :=
  checked_range _ 22304 32 (by decide +kernel)
private theorem signRange22336 : Checked (pieceOK sweep) 22336 22368 :=
  checked_range _ 22336 32 (by decide +kernel)
private theorem signRange22368 : Checked (pieceOK sweep) 22368 22400 :=
  checked_range _ 22368 32 (by decide +kernel)
private theorem signRange22400 : Checked (pieceOK sweep) 22400 22432 :=
  checked_range _ 22400 32 (by decide +kernel)
private theorem signRange22432 : Checked (pieceOK sweep) 22432 22464 :=
  checked_range _ 22432 32 (by decide +kernel)
private theorem signRange22464 : Checked (pieceOK sweep) 22464 22496 :=
  checked_range _ 22464 32 (by decide +kernel)
private theorem signRange22496 : Checked (pieceOK sweep) 22496 22528 :=
  checked_range _ 22496 32 (by decide +kernel)
theorem signBlock21 : Checked (pieceOK sweep) 21504 22528 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange21504 signRange21536) (Sweep.Checked.join signRange21568 signRange21600)) (Sweep.Checked.join (Sweep.Checked.join signRange21632 signRange21664) (Sweep.Checked.join signRange21696 signRange21728))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange21760 signRange21792) (Sweep.Checked.join signRange21824 signRange21856)) (Sweep.Checked.join (Sweep.Checked.join signRange21888 signRange21920) (Sweep.Checked.join signRange21952 signRange21984)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange22016 signRange22048) (Sweep.Checked.join signRange22080 signRange22112)) (Sweep.Checked.join (Sweep.Checked.join signRange22144 signRange22176) (Sweep.Checked.join signRange22208 signRange22240))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange22272 signRange22304) (Sweep.Checked.join signRange22336 signRange22368)) (Sweep.Checked.join (Sweep.Checked.join signRange22400 signRange22432) (Sweep.Checked.join signRange22464 signRange22496)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
