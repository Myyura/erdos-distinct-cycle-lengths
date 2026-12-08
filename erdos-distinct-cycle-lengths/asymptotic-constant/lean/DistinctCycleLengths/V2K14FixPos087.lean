module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange89088 : Checked (pieceOK sweep) 89088 89120 :=
  checked_range _ 89088 32 (by decide +kernel)
private theorem signRange89120 : Checked (pieceOK sweep) 89120 89152 :=
  checked_range _ 89120 32 (by decide +kernel)
private theorem signRange89152 : Checked (pieceOK sweep) 89152 89184 :=
  checked_range _ 89152 32 (by decide +kernel)
private theorem signRange89184 : Checked (pieceOK sweep) 89184 89216 :=
  checked_range _ 89184 32 (by decide +kernel)
private theorem signRange89216 : Checked (pieceOK sweep) 89216 89248 :=
  checked_range _ 89216 32 (by decide +kernel)
private theorem signRange89248 : Checked (pieceOK sweep) 89248 89280 :=
  checked_range _ 89248 32 (by decide +kernel)
private theorem signRange89280 : Checked (pieceOK sweep) 89280 89312 :=
  checked_range _ 89280 32 (by decide +kernel)
private theorem signRange89312 : Checked (pieceOK sweep) 89312 89344 :=
  checked_range _ 89312 32 (by decide +kernel)
private theorem signRange89344 : Checked (pieceOK sweep) 89344 89376 :=
  checked_range _ 89344 32 (by decide +kernel)
private theorem signRange89376 : Checked (pieceOK sweep) 89376 89408 :=
  checked_range _ 89376 32 (by decide +kernel)
private theorem signRange89408 : Checked (pieceOK sweep) 89408 89440 :=
  checked_range _ 89408 32 (by decide +kernel)
private theorem signRange89440 : Checked (pieceOK sweep) 89440 89472 :=
  checked_range _ 89440 32 (by decide +kernel)
private theorem signRange89472 : Checked (pieceOK sweep) 89472 89504 :=
  checked_range _ 89472 32 (by decide +kernel)
private theorem signRange89504 : Checked (pieceOK sweep) 89504 89536 :=
  checked_range _ 89504 32 (by decide +kernel)
private theorem signRange89536 : Checked (pieceOK sweep) 89536 89568 :=
  checked_range _ 89536 32 (by decide +kernel)
private theorem signRange89568 : Checked (pieceOK sweep) 89568 89600 :=
  checked_range _ 89568 32 (by decide +kernel)
private theorem signRange89600 : Checked (pieceOK sweep) 89600 89632 :=
  checked_range _ 89600 32 (by decide +kernel)
private theorem signRange89632 : Checked (pieceOK sweep) 89632 89664 :=
  checked_range _ 89632 32 (by decide +kernel)
private theorem signRange89664 : Checked (pieceOK sweep) 89664 89696 :=
  checked_range _ 89664 32 (by decide +kernel)
private theorem signRange89696 : Checked (pieceOK sweep) 89696 89728 :=
  checked_range _ 89696 32 (by decide +kernel)
private theorem signRange89728 : Checked (pieceOK sweep) 89728 89760 :=
  checked_range _ 89728 32 (by decide +kernel)
private theorem signRange89760 : Checked (pieceOK sweep) 89760 89792 :=
  checked_range _ 89760 32 (by decide +kernel)
private theorem signRange89792 : Checked (pieceOK sweep) 89792 89824 :=
  checked_range _ 89792 32 (by decide +kernel)
private theorem signRange89824 : Checked (pieceOK sweep) 89824 89856 :=
  checked_range _ 89824 32 (by decide +kernel)
private theorem signRange89856 : Checked (pieceOK sweep) 89856 89888 :=
  checked_range _ 89856 32 (by decide +kernel)
private theorem signRange89888 : Checked (pieceOK sweep) 89888 89920 :=
  checked_range _ 89888 32 (by decide +kernel)
private theorem signRange89920 : Checked (pieceOK sweep) 89920 89952 :=
  checked_range _ 89920 32 (by decide +kernel)
private theorem signRange89952 : Checked (pieceOK sweep) 89952 89984 :=
  checked_range _ 89952 32 (by decide +kernel)
private theorem signRange89984 : Checked (pieceOK sweep) 89984 90016 :=
  checked_range _ 89984 32 (by decide +kernel)
private theorem signRange90016 : Checked (pieceOK sweep) 90016 90048 :=
  checked_range _ 90016 32 (by decide +kernel)
private theorem signRange90048 : Checked (pieceOK sweep) 90048 90080 :=
  checked_range _ 90048 32 (by decide +kernel)
private theorem signRange90080 : Checked (pieceOK sweep) 90080 90112 :=
  checked_range _ 90080 32 (by decide +kernel)
theorem signBlock87 : Checked (pieceOK sweep) 89088 90112 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange89088 signRange89120) (Sweep.Checked.join signRange89152 signRange89184)) (Sweep.Checked.join (Sweep.Checked.join signRange89216 signRange89248) (Sweep.Checked.join signRange89280 signRange89312))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange89344 signRange89376) (Sweep.Checked.join signRange89408 signRange89440)) (Sweep.Checked.join (Sweep.Checked.join signRange89472 signRange89504) (Sweep.Checked.join signRange89536 signRange89568)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange89600 signRange89632) (Sweep.Checked.join signRange89664 signRange89696)) (Sweep.Checked.join (Sweep.Checked.join signRange89728 signRange89760) (Sweep.Checked.join signRange89792 signRange89824))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange89856 signRange89888) (Sweep.Checked.join signRange89920 signRange89952)) (Sweep.Checked.join (Sweep.Checked.join signRange89984 signRange90016) (Sweep.Checked.join signRange90048 signRange90080)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
