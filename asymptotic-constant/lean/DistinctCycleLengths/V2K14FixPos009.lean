module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange9216 : Checked (pieceOK sweep) 9216 9248 :=
  checked_range _ 9216 32 (by decide +kernel)
private theorem signRange9248 : Checked (pieceOK sweep) 9248 9280 :=
  checked_range _ 9248 32 (by decide +kernel)
private theorem signRange9280 : Checked (pieceOK sweep) 9280 9312 :=
  checked_range _ 9280 32 (by decide +kernel)
private theorem signRange9312 : Checked (pieceOK sweep) 9312 9344 :=
  checked_range _ 9312 32 (by decide +kernel)
private theorem signRange9344 : Checked (pieceOK sweep) 9344 9376 :=
  checked_range _ 9344 32 (by decide +kernel)
private theorem signRange9376 : Checked (pieceOK sweep) 9376 9408 :=
  checked_range _ 9376 32 (by decide +kernel)
private theorem signRange9408 : Checked (pieceOK sweep) 9408 9440 :=
  checked_range _ 9408 32 (by decide +kernel)
private theorem signRange9440 : Checked (pieceOK sweep) 9440 9472 :=
  checked_range _ 9440 32 (by decide +kernel)
private theorem signRange9472 : Checked (pieceOK sweep) 9472 9504 :=
  checked_range _ 9472 32 (by decide +kernel)
private theorem signRange9504 : Checked (pieceOK sweep) 9504 9536 :=
  checked_range _ 9504 32 (by decide +kernel)
private theorem signRange9536 : Checked (pieceOK sweep) 9536 9568 :=
  checked_range _ 9536 32 (by decide +kernel)
private theorem signRange9568 : Checked (pieceOK sweep) 9568 9600 :=
  checked_range _ 9568 32 (by decide +kernel)
private theorem signRange9600 : Checked (pieceOK sweep) 9600 9632 :=
  checked_range _ 9600 32 (by decide +kernel)
private theorem signRange9632 : Checked (pieceOK sweep) 9632 9664 :=
  checked_range _ 9632 32 (by decide +kernel)
private theorem signRange9664 : Checked (pieceOK sweep) 9664 9696 :=
  checked_range _ 9664 32 (by decide +kernel)
private theorem signRange9696 : Checked (pieceOK sweep) 9696 9728 :=
  checked_range _ 9696 32 (by decide +kernel)
private theorem signRange9728 : Checked (pieceOK sweep) 9728 9760 :=
  checked_range _ 9728 32 (by decide +kernel)
private theorem signRange9760 : Checked (pieceOK sweep) 9760 9792 :=
  checked_range _ 9760 32 (by decide +kernel)
private theorem signRange9792 : Checked (pieceOK sweep) 9792 9824 :=
  checked_range _ 9792 32 (by decide +kernel)
private theorem signRange9824 : Checked (pieceOK sweep) 9824 9856 :=
  checked_range _ 9824 32 (by decide +kernel)
private theorem signRange9856 : Checked (pieceOK sweep) 9856 9888 :=
  checked_range _ 9856 32 (by decide +kernel)
private theorem signRange9888 : Checked (pieceOK sweep) 9888 9920 :=
  checked_range _ 9888 32 (by decide +kernel)
private theorem signRange9920 : Checked (pieceOK sweep) 9920 9952 :=
  checked_range _ 9920 32 (by decide +kernel)
private theorem signRange9952 : Checked (pieceOK sweep) 9952 9984 :=
  checked_range _ 9952 32 (by decide +kernel)
private theorem signRange9984 : Checked (pieceOK sweep) 9984 10016 :=
  checked_range _ 9984 32 (by decide +kernel)
private theorem signRange10016 : Checked (pieceOK sweep) 10016 10048 :=
  checked_range _ 10016 32 (by decide +kernel)
private theorem signRange10048 : Checked (pieceOK sweep) 10048 10080 :=
  checked_range _ 10048 32 (by decide +kernel)
private theorem signRange10080 : Checked (pieceOK sweep) 10080 10112 :=
  checked_range _ 10080 32 (by decide +kernel)
private theorem signRange10112 : Checked (pieceOK sweep) 10112 10144 :=
  checked_range _ 10112 32 (by decide +kernel)
private theorem signRange10144 : Checked (pieceOK sweep) 10144 10176 :=
  checked_range _ 10144 32 (by decide +kernel)
private theorem signRange10176 : Checked (pieceOK sweep) 10176 10208 :=
  checked_range _ 10176 32 (by decide +kernel)
private theorem signRange10208 : Checked (pieceOK sweep) 10208 10240 :=
  checked_range _ 10208 32 (by decide +kernel)
theorem signBlock9 : Checked (pieceOK sweep) 9216 10240 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange9216 signRange9248) (Sweep.Checked.join signRange9280 signRange9312)) (Sweep.Checked.join (Sweep.Checked.join signRange9344 signRange9376) (Sweep.Checked.join signRange9408 signRange9440))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange9472 signRange9504) (Sweep.Checked.join signRange9536 signRange9568)) (Sweep.Checked.join (Sweep.Checked.join signRange9600 signRange9632) (Sweep.Checked.join signRange9664 signRange9696)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange9728 signRange9760) (Sweep.Checked.join signRange9792 signRange9824)) (Sweep.Checked.join (Sweep.Checked.join signRange9856 signRange9888) (Sweep.Checked.join signRange9920 signRange9952))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange9984 signRange10016) (Sweep.Checked.join signRange10048 signRange10080)) (Sweep.Checked.join (Sweep.Checked.join signRange10112 signRange10144) (Sweep.Checked.join signRange10176 signRange10208)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
