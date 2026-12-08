module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange0 : Checked (pieceOK sweep) 0 32 :=
  checked_range _ 0 32 (by decide +kernel)
private theorem signRange32 : Checked (pieceOK sweep) 32 64 :=
  checked_range _ 32 32 (by decide +kernel)
private theorem signRange64 : Checked (pieceOK sweep) 64 96 :=
  checked_range _ 64 32 (by decide +kernel)
private theorem signRange96 : Checked (pieceOK sweep) 96 128 :=
  checked_range _ 96 32 (by decide +kernel)
private theorem signRange128 : Checked (pieceOK sweep) 128 160 :=
  checked_range _ 128 32 (by decide +kernel)
private theorem signRange160 : Checked (pieceOK sweep) 160 192 :=
  checked_range _ 160 32 (by decide +kernel)
private theorem signRange192 : Checked (pieceOK sweep) 192 224 :=
  checked_range _ 192 32 (by decide +kernel)
private theorem signRange224 : Checked (pieceOK sweep) 224 256 :=
  checked_range _ 224 32 (by decide +kernel)
private theorem signRange256 : Checked (pieceOK sweep) 256 288 :=
  checked_range _ 256 32 (by decide +kernel)
private theorem signRange288 : Checked (pieceOK sweep) 288 320 :=
  checked_range _ 288 32 (by decide +kernel)
private theorem signRange320 : Checked (pieceOK sweep) 320 352 :=
  checked_range _ 320 32 (by decide +kernel)
private theorem signRange352 : Checked (pieceOK sweep) 352 384 :=
  checked_range _ 352 32 (by decide +kernel)
private theorem signRange384 : Checked (pieceOK sweep) 384 416 :=
  checked_range _ 384 32 (by decide +kernel)
private theorem signRange416 : Checked (pieceOK sweep) 416 448 :=
  checked_range _ 416 32 (by decide +kernel)
private theorem signRange448 : Checked (pieceOK sweep) 448 480 :=
  checked_range _ 448 32 (by decide +kernel)
private theorem signRange480 : Checked (pieceOK sweep) 480 512 :=
  checked_range _ 480 32 (by decide +kernel)
private theorem signRange512 : Checked (pieceOK sweep) 512 544 :=
  checked_range _ 512 32 (by decide +kernel)
private theorem signRange544 : Checked (pieceOK sweep) 544 576 :=
  checked_range _ 544 32 (by decide +kernel)
private theorem signRange576 : Checked (pieceOK sweep) 576 608 :=
  checked_range _ 576 32 (by decide +kernel)
private theorem signRange608 : Checked (pieceOK sweep) 608 640 :=
  checked_range _ 608 32 (by decide +kernel)
private theorem signRange640 : Checked (pieceOK sweep) 640 672 :=
  checked_range _ 640 32 (by decide +kernel)
private theorem signRange672 : Checked (pieceOK sweep) 672 704 :=
  checked_range _ 672 32 (by decide +kernel)
private theorem signRange704 : Checked (pieceOK sweep) 704 736 :=
  checked_range _ 704 32 (by decide +kernel)
private theorem signRange736 : Checked (pieceOK sweep) 736 768 :=
  checked_range _ 736 32 (by decide +kernel)
private theorem signRange768 : Checked (pieceOK sweep) 768 800 :=
  checked_range _ 768 32 (by decide +kernel)
private theorem signRange800 : Checked (pieceOK sweep) 800 832 :=
  checked_range _ 800 32 (by decide +kernel)
private theorem signRange832 : Checked (pieceOK sweep) 832 864 :=
  checked_range _ 832 32 (by decide +kernel)
private theorem signRange864 : Checked (pieceOK sweep) 864 896 :=
  checked_range _ 864 32 (by decide +kernel)
private theorem signRange896 : Checked (pieceOK sweep) 896 928 :=
  checked_range _ 896 32 (by decide +kernel)
private theorem signRange928 : Checked (pieceOK sweep) 928 960 :=
  checked_range _ 928 32 (by decide +kernel)
private theorem signRange960 : Checked (pieceOK sweep) 960 992 :=
  checked_range _ 960 32 (by decide +kernel)
private theorem signRange992 : Checked (pieceOK sweep) 992 1024 :=
  checked_range _ 992 32 (by decide +kernel)
theorem signBlock0 : Checked (pieceOK sweep) 0 1024 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange0 signRange32) (Sweep.Checked.join signRange64 signRange96)) (Sweep.Checked.join (Sweep.Checked.join signRange128 signRange160) (Sweep.Checked.join signRange192 signRange224))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange256 signRange288) (Sweep.Checked.join signRange320 signRange352)) (Sweep.Checked.join (Sweep.Checked.join signRange384 signRange416) (Sweep.Checked.join signRange448 signRange480)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange512 signRange544) (Sweep.Checked.join signRange576 signRange608)) (Sweep.Checked.join (Sweep.Checked.join signRange640 signRange672) (Sweep.Checked.join signRange704 signRange736))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange768 signRange800) (Sweep.Checked.join signRange832 signRange864)) (Sweep.Checked.join (Sweep.Checked.join signRange896 signRange928) (Sweep.Checked.join signRange960 signRange992)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
