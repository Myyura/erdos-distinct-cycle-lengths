module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange62464 : Checked (pieceOK sweep) 62464 62496 :=
  checked_range _ 62464 32 (by decide +kernel)
private theorem signRange62496 : Checked (pieceOK sweep) 62496 62528 :=
  checked_range _ 62496 32 (by decide +kernel)
private theorem signRange62528 : Checked (pieceOK sweep) 62528 62560 :=
  checked_range _ 62528 32 (by decide +kernel)
private theorem signRange62560 : Checked (pieceOK sweep) 62560 62592 :=
  checked_range _ 62560 32 (by decide +kernel)
private theorem signRange62592 : Checked (pieceOK sweep) 62592 62624 :=
  checked_range _ 62592 32 (by decide +kernel)
private theorem signRange62624 : Checked (pieceOK sweep) 62624 62656 :=
  checked_range _ 62624 32 (by decide +kernel)
private theorem signRange62656 : Checked (pieceOK sweep) 62656 62688 :=
  checked_range _ 62656 32 (by decide +kernel)
private theorem signRange62688 : Checked (pieceOK sweep) 62688 62720 :=
  checked_range _ 62688 32 (by decide +kernel)
private theorem signRange62720 : Checked (pieceOK sweep) 62720 62752 :=
  checked_range _ 62720 32 (by decide +kernel)
private theorem signRange62752 : Checked (pieceOK sweep) 62752 62784 :=
  checked_range _ 62752 32 (by decide +kernel)
private theorem signRange62784 : Checked (pieceOK sweep) 62784 62816 :=
  checked_range _ 62784 32 (by decide +kernel)
private theorem signRange62816 : Checked (pieceOK sweep) 62816 62848 :=
  checked_range _ 62816 32 (by decide +kernel)
private theorem signRange62848 : Checked (pieceOK sweep) 62848 62880 :=
  checked_range _ 62848 32 (by decide +kernel)
private theorem signRange62880 : Checked (pieceOK sweep) 62880 62912 :=
  checked_range _ 62880 32 (by decide +kernel)
private theorem signRange62912 : Checked (pieceOK sweep) 62912 62944 :=
  checked_range _ 62912 32 (by decide +kernel)
private theorem signRange62944 : Checked (pieceOK sweep) 62944 62976 :=
  checked_range _ 62944 32 (by decide +kernel)
private theorem signRange62976 : Checked (pieceOK sweep) 62976 63008 :=
  checked_range _ 62976 32 (by decide +kernel)
private theorem signRange63008 : Checked (pieceOK sweep) 63008 63040 :=
  checked_range _ 63008 32 (by decide +kernel)
private theorem signRange63040 : Checked (pieceOK sweep) 63040 63072 :=
  checked_range _ 63040 32 (by decide +kernel)
private theorem signRange63072 : Checked (pieceOK sweep) 63072 63104 :=
  checked_range _ 63072 32 (by decide +kernel)
private theorem signRange63104 : Checked (pieceOK sweep) 63104 63136 :=
  checked_range _ 63104 32 (by decide +kernel)
private theorem signRange63136 : Checked (pieceOK sweep) 63136 63168 :=
  checked_range _ 63136 32 (by decide +kernel)
private theorem signRange63168 : Checked (pieceOK sweep) 63168 63200 :=
  checked_range _ 63168 32 (by decide +kernel)
private theorem signRange63200 : Checked (pieceOK sweep) 63200 63232 :=
  checked_range _ 63200 32 (by decide +kernel)
private theorem signRange63232 : Checked (pieceOK sweep) 63232 63264 :=
  checked_range _ 63232 32 (by decide +kernel)
private theorem signRange63264 : Checked (pieceOK sweep) 63264 63296 :=
  checked_range _ 63264 32 (by decide +kernel)
private theorem signRange63296 : Checked (pieceOK sweep) 63296 63328 :=
  checked_range _ 63296 32 (by decide +kernel)
private theorem signRange63328 : Checked (pieceOK sweep) 63328 63360 :=
  checked_range _ 63328 32 (by decide +kernel)
private theorem signRange63360 : Checked (pieceOK sweep) 63360 63392 :=
  checked_range _ 63360 32 (by decide +kernel)
private theorem signRange63392 : Checked (pieceOK sweep) 63392 63424 :=
  checked_range _ 63392 32 (by decide +kernel)
private theorem signRange63424 : Checked (pieceOK sweep) 63424 63456 :=
  checked_range _ 63424 32 (by decide +kernel)
private theorem signRange63456 : Checked (pieceOK sweep) 63456 63488 :=
  checked_range _ 63456 32 (by decide +kernel)
theorem signBlock61 : Checked (pieceOK sweep) 62464 63488 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange62464 signRange62496) (Sweep.Checked.join signRange62528 signRange62560)) (Sweep.Checked.join (Sweep.Checked.join signRange62592 signRange62624) (Sweep.Checked.join signRange62656 signRange62688))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange62720 signRange62752) (Sweep.Checked.join signRange62784 signRange62816)) (Sweep.Checked.join (Sweep.Checked.join signRange62848 signRange62880) (Sweep.Checked.join signRange62912 signRange62944)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange62976 signRange63008) (Sweep.Checked.join signRange63040 signRange63072)) (Sweep.Checked.join (Sweep.Checked.join signRange63104 signRange63136) (Sweep.Checked.join signRange63168 signRange63200))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange63232 signRange63264) (Sweep.Checked.join signRange63296 signRange63328)) (Sweep.Checked.join (Sweep.Checked.join signRange63360 signRange63392) (Sweep.Checked.join signRange63424 signRange63456)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
