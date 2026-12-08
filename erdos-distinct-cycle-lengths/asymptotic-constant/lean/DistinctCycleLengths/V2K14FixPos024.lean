module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange24576 : Checked (pieceOK sweep) 24576 24608 :=
  checked_range _ 24576 32 (by decide +kernel)
private theorem signRange24608 : Checked (pieceOK sweep) 24608 24640 :=
  checked_range _ 24608 32 (by decide +kernel)
private theorem signRange24640 : Checked (pieceOK sweep) 24640 24672 :=
  checked_range _ 24640 32 (by decide +kernel)
private theorem signRange24672 : Checked (pieceOK sweep) 24672 24704 :=
  checked_range _ 24672 32 (by decide +kernel)
private theorem signRange24704 : Checked (pieceOK sweep) 24704 24736 :=
  checked_range _ 24704 32 (by decide +kernel)
private theorem signRange24736 : Checked (pieceOK sweep) 24736 24768 :=
  checked_range _ 24736 32 (by decide +kernel)
private theorem signRange24768 : Checked (pieceOK sweep) 24768 24800 :=
  checked_range _ 24768 32 (by decide +kernel)
private theorem signRange24800 : Checked (pieceOK sweep) 24800 24832 :=
  checked_range _ 24800 32 (by decide +kernel)
private theorem signRange24832 : Checked (pieceOK sweep) 24832 24864 :=
  checked_range _ 24832 32 (by decide +kernel)
private theorem signRange24864 : Checked (pieceOK sweep) 24864 24896 :=
  checked_range _ 24864 32 (by decide +kernel)
private theorem signRange24896 : Checked (pieceOK sweep) 24896 24928 :=
  checked_range _ 24896 32 (by decide +kernel)
private theorem signRange24928 : Checked (pieceOK sweep) 24928 24960 :=
  checked_range _ 24928 32 (by decide +kernel)
private theorem signRange24960 : Checked (pieceOK sweep) 24960 24992 :=
  checked_range _ 24960 32 (by decide +kernel)
private theorem signRange24992 : Checked (pieceOK sweep) 24992 25024 :=
  checked_range _ 24992 32 (by decide +kernel)
private theorem signRange25024 : Checked (pieceOK sweep) 25024 25056 :=
  checked_range _ 25024 32 (by decide +kernel)
private theorem signRange25056 : Checked (pieceOK sweep) 25056 25088 :=
  checked_range _ 25056 32 (by decide +kernel)
private theorem signRange25088 : Checked (pieceOK sweep) 25088 25120 :=
  checked_range _ 25088 32 (by decide +kernel)
private theorem signRange25120 : Checked (pieceOK sweep) 25120 25152 :=
  checked_range _ 25120 32 (by decide +kernel)
private theorem signRange25152 : Checked (pieceOK sweep) 25152 25184 :=
  checked_range _ 25152 32 (by decide +kernel)
private theorem signRange25184 : Checked (pieceOK sweep) 25184 25216 :=
  checked_range _ 25184 32 (by decide +kernel)
private theorem signRange25216 : Checked (pieceOK sweep) 25216 25248 :=
  checked_range _ 25216 32 (by decide +kernel)
private theorem signRange25248 : Checked (pieceOK sweep) 25248 25280 :=
  checked_range _ 25248 32 (by decide +kernel)
private theorem signRange25280 : Checked (pieceOK sweep) 25280 25312 :=
  checked_range _ 25280 32 (by decide +kernel)
private theorem signRange25312 : Checked (pieceOK sweep) 25312 25344 :=
  checked_range _ 25312 32 (by decide +kernel)
private theorem signRange25344 : Checked (pieceOK sweep) 25344 25376 :=
  checked_range _ 25344 32 (by decide +kernel)
private theorem signRange25376 : Checked (pieceOK sweep) 25376 25408 :=
  checked_range _ 25376 32 (by decide +kernel)
private theorem signRange25408 : Checked (pieceOK sweep) 25408 25440 :=
  checked_range _ 25408 32 (by decide +kernel)
private theorem signRange25440 : Checked (pieceOK sweep) 25440 25472 :=
  checked_range _ 25440 32 (by decide +kernel)
private theorem signRange25472 : Checked (pieceOK sweep) 25472 25504 :=
  checked_range _ 25472 32 (by decide +kernel)
private theorem signRange25504 : Checked (pieceOK sweep) 25504 25536 :=
  checked_range _ 25504 32 (by decide +kernel)
private theorem signRange25536 : Checked (pieceOK sweep) 25536 25568 :=
  checked_range _ 25536 32 (by decide +kernel)
private theorem signRange25568 : Checked (pieceOK sweep) 25568 25600 :=
  checked_range _ 25568 32 (by decide +kernel)
theorem signBlock24 : Checked (pieceOK sweep) 24576 25600 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange24576 signRange24608) (Sweep.Checked.join signRange24640 signRange24672)) (Sweep.Checked.join (Sweep.Checked.join signRange24704 signRange24736) (Sweep.Checked.join signRange24768 signRange24800))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange24832 signRange24864) (Sweep.Checked.join signRange24896 signRange24928)) (Sweep.Checked.join (Sweep.Checked.join signRange24960 signRange24992) (Sweep.Checked.join signRange25024 signRange25056)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange25088 signRange25120) (Sweep.Checked.join signRange25152 signRange25184)) (Sweep.Checked.join (Sweep.Checked.join signRange25216 signRange25248) (Sweep.Checked.join signRange25280 signRange25312))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange25344 signRange25376) (Sweep.Checked.join signRange25408 signRange25440)) (Sweep.Checked.join (Sweep.Checked.join signRange25472 signRange25504) (Sweep.Checked.join signRange25536 signRange25568)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
