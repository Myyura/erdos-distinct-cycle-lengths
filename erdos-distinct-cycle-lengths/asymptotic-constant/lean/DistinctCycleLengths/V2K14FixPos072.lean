module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange73728 : Checked (pieceOK sweep) 73728 73760 :=
  checked_range _ 73728 32 (by decide +kernel)
private theorem signRange73760 : Checked (pieceOK sweep) 73760 73792 :=
  checked_range _ 73760 32 (by decide +kernel)
private theorem signRange73792 : Checked (pieceOK sweep) 73792 73824 :=
  checked_range _ 73792 32 (by decide +kernel)
private theorem signRange73824 : Checked (pieceOK sweep) 73824 73856 :=
  checked_range _ 73824 32 (by decide +kernel)
private theorem signRange73856 : Checked (pieceOK sweep) 73856 73888 :=
  checked_range _ 73856 32 (by decide +kernel)
private theorem signRange73888 : Checked (pieceOK sweep) 73888 73920 :=
  checked_range _ 73888 32 (by decide +kernel)
private theorem signRange73920 : Checked (pieceOK sweep) 73920 73952 :=
  checked_range _ 73920 32 (by decide +kernel)
private theorem signRange73952 : Checked (pieceOK sweep) 73952 73984 :=
  checked_range _ 73952 32 (by decide +kernel)
private theorem signRange73984 : Checked (pieceOK sweep) 73984 74016 :=
  checked_range _ 73984 32 (by decide +kernel)
private theorem signRange74016 : Checked (pieceOK sweep) 74016 74048 :=
  checked_range _ 74016 32 (by decide +kernel)
private theorem signRange74048 : Checked (pieceOK sweep) 74048 74080 :=
  checked_range _ 74048 32 (by decide +kernel)
private theorem signRange74080 : Checked (pieceOK sweep) 74080 74112 :=
  checked_range _ 74080 32 (by decide +kernel)
private theorem signRange74112 : Checked (pieceOK sweep) 74112 74144 :=
  checked_range _ 74112 32 (by decide +kernel)
private theorem signRange74144 : Checked (pieceOK sweep) 74144 74176 :=
  checked_range _ 74144 32 (by decide +kernel)
private theorem signRange74176 : Checked (pieceOK sweep) 74176 74208 :=
  checked_range _ 74176 32 (by decide +kernel)
private theorem signRange74208 : Checked (pieceOK sweep) 74208 74240 :=
  checked_range _ 74208 32 (by decide +kernel)
private theorem signRange74240 : Checked (pieceOK sweep) 74240 74272 :=
  checked_range _ 74240 32 (by decide +kernel)
private theorem signRange74272 : Checked (pieceOK sweep) 74272 74304 :=
  checked_range _ 74272 32 (by decide +kernel)
private theorem signRange74304 : Checked (pieceOK sweep) 74304 74336 :=
  checked_range _ 74304 32 (by decide +kernel)
private theorem signRange74336 : Checked (pieceOK sweep) 74336 74368 :=
  checked_range _ 74336 32 (by decide +kernel)
private theorem signRange74368 : Checked (pieceOK sweep) 74368 74400 :=
  checked_range _ 74368 32 (by decide +kernel)
private theorem signRange74400 : Checked (pieceOK sweep) 74400 74432 :=
  checked_range _ 74400 32 (by decide +kernel)
private theorem signRange74432 : Checked (pieceOK sweep) 74432 74464 :=
  checked_range _ 74432 32 (by decide +kernel)
private theorem signRange74464 : Checked (pieceOK sweep) 74464 74496 :=
  checked_range _ 74464 32 (by decide +kernel)
private theorem signRange74496 : Checked (pieceOK sweep) 74496 74528 :=
  checked_range _ 74496 32 (by decide +kernel)
private theorem signRange74528 : Checked (pieceOK sweep) 74528 74560 :=
  checked_range _ 74528 32 (by decide +kernel)
private theorem signRange74560 : Checked (pieceOK sweep) 74560 74592 :=
  checked_range _ 74560 32 (by decide +kernel)
private theorem signRange74592 : Checked (pieceOK sweep) 74592 74624 :=
  checked_range _ 74592 32 (by decide +kernel)
private theorem signRange74624 : Checked (pieceOK sweep) 74624 74656 :=
  checked_range _ 74624 32 (by decide +kernel)
private theorem signRange74656 : Checked (pieceOK sweep) 74656 74688 :=
  checked_range _ 74656 32 (by decide +kernel)
private theorem signRange74688 : Checked (pieceOK sweep) 74688 74720 :=
  checked_range _ 74688 32 (by decide +kernel)
private theorem signRange74720 : Checked (pieceOK sweep) 74720 74752 :=
  checked_range _ 74720 32 (by decide +kernel)
theorem signBlock72 : Checked (pieceOK sweep) 73728 74752 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange73728 signRange73760) (Sweep.Checked.join signRange73792 signRange73824)) (Sweep.Checked.join (Sweep.Checked.join signRange73856 signRange73888) (Sweep.Checked.join signRange73920 signRange73952))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange73984 signRange74016) (Sweep.Checked.join signRange74048 signRange74080)) (Sweep.Checked.join (Sweep.Checked.join signRange74112 signRange74144) (Sweep.Checked.join signRange74176 signRange74208)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange74240 signRange74272) (Sweep.Checked.join signRange74304 signRange74336)) (Sweep.Checked.join (Sweep.Checked.join signRange74368 signRange74400) (Sweep.Checked.join signRange74432 signRange74464))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange74496 signRange74528) (Sweep.Checked.join signRange74560 signRange74592)) (Sweep.Checked.join (Sweep.Checked.join signRange74624 signRange74656) (Sweep.Checked.join signRange74688 signRange74720)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
