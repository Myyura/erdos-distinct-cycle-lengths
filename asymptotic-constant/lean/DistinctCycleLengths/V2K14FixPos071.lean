module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange72704 : Checked (pieceOK sweep) 72704 72736 :=
  checked_range _ 72704 32 (by decide +kernel)
private theorem signRange72736 : Checked (pieceOK sweep) 72736 72768 :=
  checked_range _ 72736 32 (by decide +kernel)
private theorem signRange72768 : Checked (pieceOK sweep) 72768 72800 :=
  checked_range _ 72768 32 (by decide +kernel)
private theorem signRange72800 : Checked (pieceOK sweep) 72800 72832 :=
  checked_range _ 72800 32 (by decide +kernel)
private theorem signRange72832 : Checked (pieceOK sweep) 72832 72864 :=
  checked_range _ 72832 32 (by decide +kernel)
private theorem signRange72864 : Checked (pieceOK sweep) 72864 72896 :=
  checked_range _ 72864 32 (by decide +kernel)
private theorem signRange72896 : Checked (pieceOK sweep) 72896 72928 :=
  checked_range _ 72896 32 (by decide +kernel)
private theorem signRange72928 : Checked (pieceOK sweep) 72928 72960 :=
  checked_range _ 72928 32 (by decide +kernel)
private theorem signRange72960 : Checked (pieceOK sweep) 72960 72992 :=
  checked_range _ 72960 32 (by decide +kernel)
private theorem signRange72992 : Checked (pieceOK sweep) 72992 73024 :=
  checked_range _ 72992 32 (by decide +kernel)
private theorem signRange73024 : Checked (pieceOK sweep) 73024 73056 :=
  checked_range _ 73024 32 (by decide +kernel)
private theorem signRange73056 : Checked (pieceOK sweep) 73056 73088 :=
  checked_range _ 73056 32 (by decide +kernel)
private theorem signRange73088 : Checked (pieceOK sweep) 73088 73120 :=
  checked_range _ 73088 32 (by decide +kernel)
private theorem signRange73120 : Checked (pieceOK sweep) 73120 73152 :=
  checked_range _ 73120 32 (by decide +kernel)
private theorem signRange73152 : Checked (pieceOK sweep) 73152 73184 :=
  checked_range _ 73152 32 (by decide +kernel)
private theorem signRange73184 : Checked (pieceOK sweep) 73184 73216 :=
  checked_range _ 73184 32 (by decide +kernel)
private theorem signRange73216 : Checked (pieceOK sweep) 73216 73248 :=
  checked_range _ 73216 32 (by decide +kernel)
private theorem signRange73248 : Checked (pieceOK sweep) 73248 73280 :=
  checked_range _ 73248 32 (by decide +kernel)
private theorem signRange73280 : Checked (pieceOK sweep) 73280 73312 :=
  checked_range _ 73280 32 (by decide +kernel)
private theorem signRange73312 : Checked (pieceOK sweep) 73312 73344 :=
  checked_range _ 73312 32 (by decide +kernel)
private theorem signRange73344 : Checked (pieceOK sweep) 73344 73376 :=
  checked_range _ 73344 32 (by decide +kernel)
private theorem signRange73376 : Checked (pieceOK sweep) 73376 73408 :=
  checked_range _ 73376 32 (by decide +kernel)
private theorem signRange73408 : Checked (pieceOK sweep) 73408 73440 :=
  checked_range _ 73408 32 (by decide +kernel)
private theorem signRange73440 : Checked (pieceOK sweep) 73440 73472 :=
  checked_range _ 73440 32 (by decide +kernel)
private theorem signRange73472 : Checked (pieceOK sweep) 73472 73504 :=
  checked_range _ 73472 32 (by decide +kernel)
private theorem signRange73504 : Checked (pieceOK sweep) 73504 73536 :=
  checked_range _ 73504 32 (by decide +kernel)
private theorem signRange73536 : Checked (pieceOK sweep) 73536 73568 :=
  checked_range _ 73536 32 (by decide +kernel)
private theorem signRange73568 : Checked (pieceOK sweep) 73568 73600 :=
  checked_range _ 73568 32 (by decide +kernel)
private theorem signRange73600 : Checked (pieceOK sweep) 73600 73632 :=
  checked_range _ 73600 32 (by decide +kernel)
private theorem signRange73632 : Checked (pieceOK sweep) 73632 73664 :=
  checked_range _ 73632 32 (by decide +kernel)
private theorem signRange73664 : Checked (pieceOK sweep) 73664 73696 :=
  checked_range _ 73664 32 (by decide +kernel)
private theorem signRange73696 : Checked (pieceOK sweep) 73696 73728 :=
  checked_range _ 73696 32 (by decide +kernel)
theorem signBlock71 : Checked (pieceOK sweep) 72704 73728 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange72704 signRange72736) (Sweep.Checked.join signRange72768 signRange72800)) (Sweep.Checked.join (Sweep.Checked.join signRange72832 signRange72864) (Sweep.Checked.join signRange72896 signRange72928))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange72960 signRange72992) (Sweep.Checked.join signRange73024 signRange73056)) (Sweep.Checked.join (Sweep.Checked.join signRange73088 signRange73120) (Sweep.Checked.join signRange73152 signRange73184)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange73216 signRange73248) (Sweep.Checked.join signRange73280 signRange73312)) (Sweep.Checked.join (Sweep.Checked.join signRange73344 signRange73376) (Sweep.Checked.join signRange73408 signRange73440))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange73472 signRange73504) (Sweep.Checked.join signRange73536 signRange73568)) (Sweep.Checked.join (Sweep.Checked.join signRange73600 signRange73632) (Sweep.Checked.join signRange73664 signRange73696)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
