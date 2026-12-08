module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange40960 : Checked (pieceOK sweep) 40960 40992 :=
  checked_range _ 40960 32 (by decide +kernel)
private theorem signRange40992 : Checked (pieceOK sweep) 40992 41024 :=
  checked_range _ 40992 32 (by decide +kernel)
private theorem signRange41024 : Checked (pieceOK sweep) 41024 41056 :=
  checked_range _ 41024 32 (by decide +kernel)
private theorem signRange41056 : Checked (pieceOK sweep) 41056 41088 :=
  checked_range _ 41056 32 (by decide +kernel)
private theorem signRange41088 : Checked (pieceOK sweep) 41088 41120 :=
  checked_range _ 41088 32 (by decide +kernel)
private theorem signRange41120 : Checked (pieceOK sweep) 41120 41152 :=
  checked_range _ 41120 32 (by decide +kernel)
private theorem signRange41152 : Checked (pieceOK sweep) 41152 41184 :=
  checked_range _ 41152 32 (by decide +kernel)
private theorem signRange41184 : Checked (pieceOK sweep) 41184 41216 :=
  checked_range _ 41184 32 (by decide +kernel)
private theorem signRange41216 : Checked (pieceOK sweep) 41216 41248 :=
  checked_range _ 41216 32 (by decide +kernel)
private theorem signRange41248 : Checked (pieceOK sweep) 41248 41280 :=
  checked_range _ 41248 32 (by decide +kernel)
private theorem signRange41280 : Checked (pieceOK sweep) 41280 41312 :=
  checked_range _ 41280 32 (by decide +kernel)
private theorem signRange41312 : Checked (pieceOK sweep) 41312 41344 :=
  checked_range _ 41312 32 (by decide +kernel)
private theorem signRange41344 : Checked (pieceOK sweep) 41344 41376 :=
  checked_range _ 41344 32 (by decide +kernel)
private theorem signRange41376 : Checked (pieceOK sweep) 41376 41408 :=
  checked_range _ 41376 32 (by decide +kernel)
private theorem signRange41408 : Checked (pieceOK sweep) 41408 41440 :=
  checked_range _ 41408 32 (by decide +kernel)
private theorem signRange41440 : Checked (pieceOK sweep) 41440 41472 :=
  checked_range _ 41440 32 (by decide +kernel)
private theorem signRange41472 : Checked (pieceOK sweep) 41472 41504 :=
  checked_range _ 41472 32 (by decide +kernel)
private theorem signRange41504 : Checked (pieceOK sweep) 41504 41536 :=
  checked_range _ 41504 32 (by decide +kernel)
private theorem signRange41536 : Checked (pieceOK sweep) 41536 41568 :=
  checked_range _ 41536 32 (by decide +kernel)
private theorem signRange41568 : Checked (pieceOK sweep) 41568 41600 :=
  checked_range _ 41568 32 (by decide +kernel)
private theorem signRange41600 : Checked (pieceOK sweep) 41600 41632 :=
  checked_range _ 41600 32 (by decide +kernel)
private theorem signRange41632 : Checked (pieceOK sweep) 41632 41664 :=
  checked_range _ 41632 32 (by decide +kernel)
private theorem signRange41664 : Checked (pieceOK sweep) 41664 41696 :=
  checked_range _ 41664 32 (by decide +kernel)
private theorem signRange41696 : Checked (pieceOK sweep) 41696 41728 :=
  checked_range _ 41696 32 (by decide +kernel)
private theorem signRange41728 : Checked (pieceOK sweep) 41728 41760 :=
  checked_range _ 41728 32 (by decide +kernel)
private theorem signRange41760 : Checked (pieceOK sweep) 41760 41792 :=
  checked_range _ 41760 32 (by decide +kernel)
private theorem signRange41792 : Checked (pieceOK sweep) 41792 41824 :=
  checked_range _ 41792 32 (by decide +kernel)
private theorem signRange41824 : Checked (pieceOK sweep) 41824 41856 :=
  checked_range _ 41824 32 (by decide +kernel)
private theorem signRange41856 : Checked (pieceOK sweep) 41856 41888 :=
  checked_range _ 41856 32 (by decide +kernel)
private theorem signRange41888 : Checked (pieceOK sweep) 41888 41920 :=
  checked_range _ 41888 32 (by decide +kernel)
private theorem signRange41920 : Checked (pieceOK sweep) 41920 41952 :=
  checked_range _ 41920 32 (by decide +kernel)
private theorem signRange41952 : Checked (pieceOK sweep) 41952 41984 :=
  checked_range _ 41952 32 (by decide +kernel)
theorem signBlock40 : Checked (pieceOK sweep) 40960 41984 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange40960 signRange40992) (Sweep.Checked.join signRange41024 signRange41056)) (Sweep.Checked.join (Sweep.Checked.join signRange41088 signRange41120) (Sweep.Checked.join signRange41152 signRange41184))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange41216 signRange41248) (Sweep.Checked.join signRange41280 signRange41312)) (Sweep.Checked.join (Sweep.Checked.join signRange41344 signRange41376) (Sweep.Checked.join signRange41408 signRange41440)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange41472 signRange41504) (Sweep.Checked.join signRange41536 signRange41568)) (Sweep.Checked.join (Sweep.Checked.join signRange41600 signRange41632) (Sweep.Checked.join signRange41664 signRange41696))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange41728 signRange41760) (Sweep.Checked.join signRange41792 signRange41824)) (Sweep.Checked.join (Sweep.Checked.join signRange41856 signRange41888) (Sweep.Checked.join signRange41920 signRange41952)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
