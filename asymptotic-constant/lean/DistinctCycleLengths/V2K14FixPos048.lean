module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange49152 : Checked (pieceOK sweep) 49152 49184 :=
  checked_range _ 49152 32 (by decide +kernel)
private theorem signRange49184 : Checked (pieceOK sweep) 49184 49216 :=
  checked_range _ 49184 32 (by decide +kernel)
private theorem signRange49216 : Checked (pieceOK sweep) 49216 49248 :=
  checked_range _ 49216 32 (by decide +kernel)
private theorem signRange49248 : Checked (pieceOK sweep) 49248 49280 :=
  checked_range _ 49248 32 (by decide +kernel)
private theorem signRange49280 : Checked (pieceOK sweep) 49280 49312 :=
  checked_range _ 49280 32 (by decide +kernel)
private theorem signRange49312 : Checked (pieceOK sweep) 49312 49344 :=
  checked_range _ 49312 32 (by decide +kernel)
private theorem signRange49344 : Checked (pieceOK sweep) 49344 49376 :=
  checked_range _ 49344 32 (by decide +kernel)
private theorem signRange49376 : Checked (pieceOK sweep) 49376 49408 :=
  checked_range _ 49376 32 (by decide +kernel)
private theorem signRange49408 : Checked (pieceOK sweep) 49408 49440 :=
  checked_range _ 49408 32 (by decide +kernel)
private theorem signRange49440 : Checked (pieceOK sweep) 49440 49472 :=
  checked_range _ 49440 32 (by decide +kernel)
private theorem signRange49472 : Checked (pieceOK sweep) 49472 49504 :=
  checked_range _ 49472 32 (by decide +kernel)
private theorem signRange49504 : Checked (pieceOK sweep) 49504 49536 :=
  checked_range _ 49504 32 (by decide +kernel)
private theorem signRange49536 : Checked (pieceOK sweep) 49536 49568 :=
  checked_range _ 49536 32 (by decide +kernel)
private theorem signRange49568 : Checked (pieceOK sweep) 49568 49600 :=
  checked_range _ 49568 32 (by decide +kernel)
private theorem signRange49600 : Checked (pieceOK sweep) 49600 49632 :=
  checked_range _ 49600 32 (by decide +kernel)
private theorem signRange49632 : Checked (pieceOK sweep) 49632 49664 :=
  checked_range _ 49632 32 (by decide +kernel)
private theorem signRange49664 : Checked (pieceOK sweep) 49664 49696 :=
  checked_range _ 49664 32 (by decide +kernel)
private theorem signRange49696 : Checked (pieceOK sweep) 49696 49728 :=
  checked_range _ 49696 32 (by decide +kernel)
private theorem signRange49728 : Checked (pieceOK sweep) 49728 49760 :=
  checked_range _ 49728 32 (by decide +kernel)
private theorem signRange49760 : Checked (pieceOK sweep) 49760 49792 :=
  checked_range _ 49760 32 (by decide +kernel)
private theorem signRange49792 : Checked (pieceOK sweep) 49792 49824 :=
  checked_range _ 49792 32 (by decide +kernel)
private theorem signRange49824 : Checked (pieceOK sweep) 49824 49856 :=
  checked_range _ 49824 32 (by decide +kernel)
private theorem signRange49856 : Checked (pieceOK sweep) 49856 49888 :=
  checked_range _ 49856 32 (by decide +kernel)
private theorem signRange49888 : Checked (pieceOK sweep) 49888 49920 :=
  checked_range _ 49888 32 (by decide +kernel)
private theorem signRange49920 : Checked (pieceOK sweep) 49920 49952 :=
  checked_range _ 49920 32 (by decide +kernel)
private theorem signRange49952 : Checked (pieceOK sweep) 49952 49984 :=
  checked_range _ 49952 32 (by decide +kernel)
private theorem signRange49984 : Checked (pieceOK sweep) 49984 50016 :=
  checked_range _ 49984 32 (by decide +kernel)
private theorem signRange50016 : Checked (pieceOK sweep) 50016 50048 :=
  checked_range _ 50016 32 (by decide +kernel)
private theorem signRange50048 : Checked (pieceOK sweep) 50048 50080 :=
  checked_range _ 50048 32 (by decide +kernel)
private theorem signRange50080 : Checked (pieceOK sweep) 50080 50112 :=
  checked_range _ 50080 32 (by decide +kernel)
private theorem signRange50112 : Checked (pieceOK sweep) 50112 50144 :=
  checked_range _ 50112 32 (by decide +kernel)
private theorem signRange50144 : Checked (pieceOK sweep) 50144 50176 :=
  checked_range _ 50144 32 (by decide +kernel)
theorem signBlock48 : Checked (pieceOK sweep) 49152 50176 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange49152 signRange49184) (Sweep.Checked.join signRange49216 signRange49248)) (Sweep.Checked.join (Sweep.Checked.join signRange49280 signRange49312) (Sweep.Checked.join signRange49344 signRange49376))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange49408 signRange49440) (Sweep.Checked.join signRange49472 signRange49504)) (Sweep.Checked.join (Sweep.Checked.join signRange49536 signRange49568) (Sweep.Checked.join signRange49600 signRange49632)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange49664 signRange49696) (Sweep.Checked.join signRange49728 signRange49760)) (Sweep.Checked.join (Sweep.Checked.join signRange49792 signRange49824) (Sweep.Checked.join signRange49856 signRange49888))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange49920 signRange49952) (Sweep.Checked.join signRange49984 signRange50016)) (Sweep.Checked.join (Sweep.Checked.join signRange50048 signRange50080) (Sweep.Checked.join signRange50112 signRange50144)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
