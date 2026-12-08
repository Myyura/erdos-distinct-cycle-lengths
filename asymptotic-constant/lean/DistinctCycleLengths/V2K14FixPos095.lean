module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange97280 : Checked (pieceOK sweep) 97280 97312 :=
  checked_range _ 97280 32 (by decide +kernel)
private theorem signRange97312 : Checked (pieceOK sweep) 97312 97344 :=
  checked_range _ 97312 32 (by decide +kernel)
private theorem signRange97344 : Checked (pieceOK sweep) 97344 97376 :=
  checked_range _ 97344 32 (by decide +kernel)
private theorem signRange97376 : Checked (pieceOK sweep) 97376 97408 :=
  checked_range _ 97376 32 (by decide +kernel)
private theorem signRange97408 : Checked (pieceOK sweep) 97408 97440 :=
  checked_range _ 97408 32 (by decide +kernel)
private theorem signRange97440 : Checked (pieceOK sweep) 97440 97472 :=
  checked_range _ 97440 32 (by decide +kernel)
private theorem signRange97472 : Checked (pieceOK sweep) 97472 97504 :=
  checked_range _ 97472 32 (by decide +kernel)
private theorem signRange97504 : Checked (pieceOK sweep) 97504 97536 :=
  checked_range _ 97504 32 (by decide +kernel)
private theorem signRange97536 : Checked (pieceOK sweep) 97536 97568 :=
  checked_range _ 97536 32 (by decide +kernel)
private theorem signRange97568 : Checked (pieceOK sweep) 97568 97600 :=
  checked_range _ 97568 32 (by decide +kernel)
private theorem signRange97600 : Checked (pieceOK sweep) 97600 97632 :=
  checked_range _ 97600 32 (by decide +kernel)
private theorem signRange97632 : Checked (pieceOK sweep) 97632 97664 :=
  checked_range _ 97632 32 (by decide +kernel)
private theorem signRange97664 : Checked (pieceOK sweep) 97664 97696 :=
  checked_range _ 97664 32 (by decide +kernel)
private theorem signRange97696 : Checked (pieceOK sweep) 97696 97728 :=
  checked_range _ 97696 32 (by decide +kernel)
private theorem signRange97728 : Checked (pieceOK sweep) 97728 97760 :=
  checked_range _ 97728 32 (by decide +kernel)
private theorem signRange97760 : Checked (pieceOK sweep) 97760 97792 :=
  checked_range _ 97760 32 (by decide +kernel)
private theorem signRange97792 : Checked (pieceOK sweep) 97792 97824 :=
  checked_range _ 97792 32 (by decide +kernel)
private theorem signRange97824 : Checked (pieceOK sweep) 97824 97856 :=
  checked_range _ 97824 32 (by decide +kernel)
private theorem signRange97856 : Checked (pieceOK sweep) 97856 97888 :=
  checked_range _ 97856 32 (by decide +kernel)
private theorem signRange97888 : Checked (pieceOK sweep) 97888 97920 :=
  checked_range _ 97888 32 (by decide +kernel)
private theorem signRange97920 : Checked (pieceOK sweep) 97920 97952 :=
  checked_range _ 97920 32 (by decide +kernel)
private theorem signRange97952 : Checked (pieceOK sweep) 97952 97984 :=
  checked_range _ 97952 32 (by decide +kernel)
private theorem signRange97984 : Checked (pieceOK sweep) 97984 98016 :=
  checked_range _ 97984 32 (by decide +kernel)
private theorem signRange98016 : Checked (pieceOK sweep) 98016 98048 :=
  checked_range _ 98016 32 (by decide +kernel)
private theorem signRange98048 : Checked (pieceOK sweep) 98048 98080 :=
  checked_range _ 98048 32 (by decide +kernel)
private theorem signRange98080 : Checked (pieceOK sweep) 98080 98112 :=
  checked_range _ 98080 32 (by decide +kernel)
private theorem signRange98112 : Checked (pieceOK sweep) 98112 98144 :=
  checked_range _ 98112 32 (by decide +kernel)
private theorem signRange98144 : Checked (pieceOK sweep) 98144 98176 :=
  checked_range _ 98144 32 (by decide +kernel)
private theorem signRange98176 : Checked (pieceOK sweep) 98176 98208 :=
  checked_range _ 98176 32 (by decide +kernel)
private theorem signRange98208 : Checked (pieceOK sweep) 98208 98240 :=
  checked_range _ 98208 32 (by decide +kernel)
private theorem signRange98240 : Checked (pieceOK sweep) 98240 98272 :=
  checked_range _ 98240 32 (by decide +kernel)
private theorem signRange98272 : Checked (pieceOK sweep) 98272 98304 :=
  checked_range _ 98272 32 (by decide +kernel)
theorem signBlock95 : Checked (pieceOK sweep) 97280 98304 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange97280 signRange97312) (Sweep.Checked.join signRange97344 signRange97376)) (Sweep.Checked.join (Sweep.Checked.join signRange97408 signRange97440) (Sweep.Checked.join signRange97472 signRange97504))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange97536 signRange97568) (Sweep.Checked.join signRange97600 signRange97632)) (Sweep.Checked.join (Sweep.Checked.join signRange97664 signRange97696) (Sweep.Checked.join signRange97728 signRange97760)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange97792 signRange97824) (Sweep.Checked.join signRange97856 signRange97888)) (Sweep.Checked.join (Sweep.Checked.join signRange97920 signRange97952) (Sweep.Checked.join signRange97984 signRange98016))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange98048 signRange98080) (Sweep.Checked.join signRange98112 signRange98144)) (Sweep.Checked.join (Sweep.Checked.join signRange98176 signRange98208) (Sweep.Checked.join signRange98240 signRange98272)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
