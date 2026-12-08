module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange61440 : Checked (pieceOK sweep) 61440 61472 :=
  checked_range _ 61440 32 (by decide +kernel)
private theorem signRange61472 : Checked (pieceOK sweep) 61472 61504 :=
  checked_range _ 61472 32 (by decide +kernel)
private theorem signRange61504 : Checked (pieceOK sweep) 61504 61536 :=
  checked_range _ 61504 32 (by decide +kernel)
private theorem signRange61536 : Checked (pieceOK sweep) 61536 61568 :=
  checked_range _ 61536 32 (by decide +kernel)
private theorem signRange61568 : Checked (pieceOK sweep) 61568 61600 :=
  checked_range _ 61568 32 (by decide +kernel)
private theorem signRange61600 : Checked (pieceOK sweep) 61600 61632 :=
  checked_range _ 61600 32 (by decide +kernel)
private theorem signRange61632 : Checked (pieceOK sweep) 61632 61664 :=
  checked_range _ 61632 32 (by decide +kernel)
private theorem signRange61664 : Checked (pieceOK sweep) 61664 61696 :=
  checked_range _ 61664 32 (by decide +kernel)
private theorem signRange61696 : Checked (pieceOK sweep) 61696 61728 :=
  checked_range _ 61696 32 (by decide +kernel)
private theorem signRange61728 : Checked (pieceOK sweep) 61728 61760 :=
  checked_range _ 61728 32 (by decide +kernel)
private theorem signRange61760 : Checked (pieceOK sweep) 61760 61792 :=
  checked_range _ 61760 32 (by decide +kernel)
private theorem signRange61792 : Checked (pieceOK sweep) 61792 61824 :=
  checked_range _ 61792 32 (by decide +kernel)
private theorem signRange61824 : Checked (pieceOK sweep) 61824 61856 :=
  checked_range _ 61824 32 (by decide +kernel)
private theorem signRange61856 : Checked (pieceOK sweep) 61856 61888 :=
  checked_range _ 61856 32 (by decide +kernel)
private theorem signRange61888 : Checked (pieceOK sweep) 61888 61920 :=
  checked_range _ 61888 32 (by decide +kernel)
private theorem signRange61920 : Checked (pieceOK sweep) 61920 61952 :=
  checked_range _ 61920 32 (by decide +kernel)
private theorem signRange61952 : Checked (pieceOK sweep) 61952 61984 :=
  checked_range _ 61952 32 (by decide +kernel)
private theorem signRange61984 : Checked (pieceOK sweep) 61984 62016 :=
  checked_range _ 61984 32 (by decide +kernel)
private theorem signRange62016 : Checked (pieceOK sweep) 62016 62048 :=
  checked_range _ 62016 32 (by decide +kernel)
private theorem signRange62048 : Checked (pieceOK sweep) 62048 62080 :=
  checked_range _ 62048 32 (by decide +kernel)
private theorem signRange62080 : Checked (pieceOK sweep) 62080 62112 :=
  checked_range _ 62080 32 (by decide +kernel)
private theorem signRange62112 : Checked (pieceOK sweep) 62112 62144 :=
  checked_range _ 62112 32 (by decide +kernel)
private theorem signRange62144 : Checked (pieceOK sweep) 62144 62176 :=
  checked_range _ 62144 32 (by decide +kernel)
private theorem signRange62176 : Checked (pieceOK sweep) 62176 62208 :=
  checked_range _ 62176 32 (by decide +kernel)
private theorem signRange62208 : Checked (pieceOK sweep) 62208 62240 :=
  checked_range _ 62208 32 (by decide +kernel)
private theorem signRange62240 : Checked (pieceOK sweep) 62240 62272 :=
  checked_range _ 62240 32 (by decide +kernel)
private theorem signRange62272 : Checked (pieceOK sweep) 62272 62304 :=
  checked_range _ 62272 32 (by decide +kernel)
private theorem signRange62304 : Checked (pieceOK sweep) 62304 62336 :=
  checked_range _ 62304 32 (by decide +kernel)
private theorem signRange62336 : Checked (pieceOK sweep) 62336 62368 :=
  checked_range _ 62336 32 (by decide +kernel)
private theorem signRange62368 : Checked (pieceOK sweep) 62368 62400 :=
  checked_range _ 62368 32 (by decide +kernel)
private theorem signRange62400 : Checked (pieceOK sweep) 62400 62432 :=
  checked_range _ 62400 32 (by decide +kernel)
private theorem signRange62432 : Checked (pieceOK sweep) 62432 62464 :=
  checked_range _ 62432 32 (by decide +kernel)
theorem signBlock60 : Checked (pieceOK sweep) 61440 62464 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange61440 signRange61472) (Sweep.Checked.join signRange61504 signRange61536)) (Sweep.Checked.join (Sweep.Checked.join signRange61568 signRange61600) (Sweep.Checked.join signRange61632 signRange61664))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange61696 signRange61728) (Sweep.Checked.join signRange61760 signRange61792)) (Sweep.Checked.join (Sweep.Checked.join signRange61824 signRange61856) (Sweep.Checked.join signRange61888 signRange61920)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange61952 signRange61984) (Sweep.Checked.join signRange62016 signRange62048)) (Sweep.Checked.join (Sweep.Checked.join signRange62080 signRange62112) (Sweep.Checked.join signRange62144 signRange62176))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange62208 signRange62240) (Sweep.Checked.join signRange62272 signRange62304)) (Sweep.Checked.join (Sweep.Checked.join signRange62336 signRange62368) (Sweep.Checked.join signRange62400 signRange62432)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
