module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange3072 : Checked (pieceOK sweep) 3072 3104 :=
  checked_range _ 3072 32 (by decide +kernel)
private theorem signRange3104 : Checked (pieceOK sweep) 3104 3136 :=
  checked_range _ 3104 32 (by decide +kernel)
private theorem signRange3136 : Checked (pieceOK sweep) 3136 3168 :=
  checked_range _ 3136 32 (by decide +kernel)
private theorem signRange3168 : Checked (pieceOK sweep) 3168 3200 :=
  checked_range _ 3168 32 (by decide +kernel)
private theorem signRange3200 : Checked (pieceOK sweep) 3200 3232 :=
  checked_range _ 3200 32 (by decide +kernel)
private theorem signRange3232 : Checked (pieceOK sweep) 3232 3264 :=
  checked_range _ 3232 32 (by decide +kernel)
private theorem signRange3264 : Checked (pieceOK sweep) 3264 3296 :=
  checked_range _ 3264 32 (by decide +kernel)
private theorem signRange3296 : Checked (pieceOK sweep) 3296 3328 :=
  checked_range _ 3296 32 (by decide +kernel)
private theorem signRange3328 : Checked (pieceOK sweep) 3328 3360 :=
  checked_range _ 3328 32 (by decide +kernel)
private theorem signRange3360 : Checked (pieceOK sweep) 3360 3392 :=
  checked_range _ 3360 32 (by decide +kernel)
private theorem signRange3392 : Checked (pieceOK sweep) 3392 3424 :=
  checked_range _ 3392 32 (by decide +kernel)
private theorem signRange3424 : Checked (pieceOK sweep) 3424 3456 :=
  checked_range _ 3424 32 (by decide +kernel)
private theorem signRange3456 : Checked (pieceOK sweep) 3456 3488 :=
  checked_range _ 3456 32 (by decide +kernel)
private theorem signRange3488 : Checked (pieceOK sweep) 3488 3520 :=
  checked_range _ 3488 32 (by decide +kernel)
private theorem signRange3520 : Checked (pieceOK sweep) 3520 3552 :=
  checked_range _ 3520 32 (by decide +kernel)
private theorem signRange3552 : Checked (pieceOK sweep) 3552 3584 :=
  checked_range _ 3552 32 (by decide +kernel)
private theorem signRange3584 : Checked (pieceOK sweep) 3584 3616 :=
  checked_range _ 3584 32 (by decide +kernel)
private theorem signRange3616 : Checked (pieceOK sweep) 3616 3648 :=
  checked_range _ 3616 32 (by decide +kernel)
private theorem signRange3648 : Checked (pieceOK sweep) 3648 3680 :=
  checked_range _ 3648 32 (by decide +kernel)
private theorem signRange3680 : Checked (pieceOK sweep) 3680 3712 :=
  checked_range _ 3680 32 (by decide +kernel)
private theorem signRange3712 : Checked (pieceOK sweep) 3712 3744 :=
  checked_range _ 3712 32 (by decide +kernel)
private theorem signRange3744 : Checked (pieceOK sweep) 3744 3776 :=
  checked_range _ 3744 32 (by decide +kernel)
private theorem signRange3776 : Checked (pieceOK sweep) 3776 3808 :=
  checked_range _ 3776 32 (by decide +kernel)
private theorem signRange3808 : Checked (pieceOK sweep) 3808 3840 :=
  checked_range _ 3808 32 (by decide +kernel)
private theorem signRange3840 : Checked (pieceOK sweep) 3840 3872 :=
  checked_range _ 3840 32 (by decide +kernel)
private theorem signRange3872 : Checked (pieceOK sweep) 3872 3904 :=
  checked_range _ 3872 32 (by decide +kernel)
private theorem signRange3904 : Checked (pieceOK sweep) 3904 3936 :=
  checked_range _ 3904 32 (by decide +kernel)
private theorem signRange3936 : Checked (pieceOK sweep) 3936 3968 :=
  checked_range _ 3936 32 (by decide +kernel)
private theorem signRange3968 : Checked (pieceOK sweep) 3968 4000 :=
  checked_range _ 3968 32 (by decide +kernel)
private theorem signRange4000 : Checked (pieceOK sweep) 4000 4032 :=
  checked_range _ 4000 32 (by decide +kernel)
private theorem signRange4032 : Checked (pieceOK sweep) 4032 4064 :=
  checked_range _ 4032 32 (by decide +kernel)
private theorem signRange4064 : Checked (pieceOK sweep) 4064 4096 :=
  checked_range _ 4064 32 (by decide +kernel)
theorem signBlock3 : Checked (pieceOK sweep) 3072 4096 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange3072 signRange3104) (Sweep.Checked.join signRange3136 signRange3168)) (Sweep.Checked.join (Sweep.Checked.join signRange3200 signRange3232) (Sweep.Checked.join signRange3264 signRange3296))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange3328 signRange3360) (Sweep.Checked.join signRange3392 signRange3424)) (Sweep.Checked.join (Sweep.Checked.join signRange3456 signRange3488) (Sweep.Checked.join signRange3520 signRange3552)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange3584 signRange3616) (Sweep.Checked.join signRange3648 signRange3680)) (Sweep.Checked.join (Sweep.Checked.join signRange3712 signRange3744) (Sweep.Checked.join signRange3776 signRange3808))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange3840 signRange3872) (Sweep.Checked.join signRange3904 signRange3936)) (Sweep.Checked.join (Sweep.Checked.join signRange3968 signRange4000) (Sweep.Checked.join signRange4032 signRange4064)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
