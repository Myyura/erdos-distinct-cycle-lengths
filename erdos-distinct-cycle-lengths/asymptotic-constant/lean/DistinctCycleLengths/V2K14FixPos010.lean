module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange10240 : Checked (pieceOK sweep) 10240 10272 :=
  checked_range _ 10240 32 (by decide +kernel)
private theorem signRange10272 : Checked (pieceOK sweep) 10272 10304 :=
  checked_range _ 10272 32 (by decide +kernel)
private theorem signRange10304 : Checked (pieceOK sweep) 10304 10336 :=
  checked_range _ 10304 32 (by decide +kernel)
private theorem signRange10336 : Checked (pieceOK sweep) 10336 10368 :=
  checked_range _ 10336 32 (by decide +kernel)
private theorem signRange10368 : Checked (pieceOK sweep) 10368 10400 :=
  checked_range _ 10368 32 (by decide +kernel)
private theorem signRange10400 : Checked (pieceOK sweep) 10400 10432 :=
  checked_range _ 10400 32 (by decide +kernel)
private theorem signRange10432 : Checked (pieceOK sweep) 10432 10464 :=
  checked_range _ 10432 32 (by decide +kernel)
private theorem signRange10464 : Checked (pieceOK sweep) 10464 10496 :=
  checked_range _ 10464 32 (by decide +kernel)
private theorem signRange10496 : Checked (pieceOK sweep) 10496 10528 :=
  checked_range _ 10496 32 (by decide +kernel)
private theorem signRange10528 : Checked (pieceOK sweep) 10528 10560 :=
  checked_range _ 10528 32 (by decide +kernel)
private theorem signRange10560 : Checked (pieceOK sweep) 10560 10592 :=
  checked_range _ 10560 32 (by decide +kernel)
private theorem signRange10592 : Checked (pieceOK sweep) 10592 10624 :=
  checked_range _ 10592 32 (by decide +kernel)
private theorem signRange10624 : Checked (pieceOK sweep) 10624 10656 :=
  checked_range _ 10624 32 (by decide +kernel)
private theorem signRange10656 : Checked (pieceOK sweep) 10656 10688 :=
  checked_range _ 10656 32 (by decide +kernel)
private theorem signRange10688 : Checked (pieceOK sweep) 10688 10720 :=
  checked_range _ 10688 32 (by decide +kernel)
private theorem signRange10720 : Checked (pieceOK sweep) 10720 10752 :=
  checked_range _ 10720 32 (by decide +kernel)
private theorem signRange10752 : Checked (pieceOK sweep) 10752 10784 :=
  checked_range _ 10752 32 (by decide +kernel)
private theorem signRange10784 : Checked (pieceOK sweep) 10784 10816 :=
  checked_range _ 10784 32 (by decide +kernel)
private theorem signRange10816 : Checked (pieceOK sweep) 10816 10848 :=
  checked_range _ 10816 32 (by decide +kernel)
private theorem signRange10848 : Checked (pieceOK sweep) 10848 10880 :=
  checked_range _ 10848 32 (by decide +kernel)
private theorem signRange10880 : Checked (pieceOK sweep) 10880 10912 :=
  checked_range _ 10880 32 (by decide +kernel)
private theorem signRange10912 : Checked (pieceOK sweep) 10912 10944 :=
  checked_range _ 10912 32 (by decide +kernel)
private theorem signRange10944 : Checked (pieceOK sweep) 10944 10976 :=
  checked_range _ 10944 32 (by decide +kernel)
private theorem signRange10976 : Checked (pieceOK sweep) 10976 11008 :=
  checked_range _ 10976 32 (by decide +kernel)
private theorem signRange11008 : Checked (pieceOK sweep) 11008 11040 :=
  checked_range _ 11008 32 (by decide +kernel)
private theorem signRange11040 : Checked (pieceOK sweep) 11040 11072 :=
  checked_range _ 11040 32 (by decide +kernel)
private theorem signRange11072 : Checked (pieceOK sweep) 11072 11104 :=
  checked_range _ 11072 32 (by decide +kernel)
private theorem signRange11104 : Checked (pieceOK sweep) 11104 11136 :=
  checked_range _ 11104 32 (by decide +kernel)
private theorem signRange11136 : Checked (pieceOK sweep) 11136 11168 :=
  checked_range _ 11136 32 (by decide +kernel)
private theorem signRange11168 : Checked (pieceOK sweep) 11168 11200 :=
  checked_range _ 11168 32 (by decide +kernel)
private theorem signRange11200 : Checked (pieceOK sweep) 11200 11232 :=
  checked_range _ 11200 32 (by decide +kernel)
private theorem signRange11232 : Checked (pieceOK sweep) 11232 11264 :=
  checked_range _ 11232 32 (by decide +kernel)
theorem signBlock10 : Checked (pieceOK sweep) 10240 11264 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange10240 signRange10272) (Sweep.Checked.join signRange10304 signRange10336)) (Sweep.Checked.join (Sweep.Checked.join signRange10368 signRange10400) (Sweep.Checked.join signRange10432 signRange10464))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange10496 signRange10528) (Sweep.Checked.join signRange10560 signRange10592)) (Sweep.Checked.join (Sweep.Checked.join signRange10624 signRange10656) (Sweep.Checked.join signRange10688 signRange10720)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange10752 signRange10784) (Sweep.Checked.join signRange10816 signRange10848)) (Sweep.Checked.join (Sweep.Checked.join signRange10880 signRange10912) (Sweep.Checked.join signRange10944 signRange10976))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange11008 signRange11040) (Sweep.Checked.join signRange11072 signRange11104)) (Sweep.Checked.join (Sweep.Checked.join signRange11136 signRange11168) (Sweep.Checked.join signRange11200 signRange11232)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
