module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange7168 : Checked (pieceOK sweep) 7168 7200 :=
  checked_range _ 7168 32 (by decide +kernel)
private theorem signRange7200 : Checked (pieceOK sweep) 7200 7232 :=
  checked_range _ 7200 32 (by decide +kernel)
private theorem signRange7232 : Checked (pieceOK sweep) 7232 7264 :=
  checked_range _ 7232 32 (by decide +kernel)
private theorem signRange7264 : Checked (pieceOK sweep) 7264 7296 :=
  checked_range _ 7264 32 (by decide +kernel)
private theorem signRange7296 : Checked (pieceOK sweep) 7296 7328 :=
  checked_range _ 7296 32 (by decide +kernel)
private theorem signRange7328 : Checked (pieceOK sweep) 7328 7360 :=
  checked_range _ 7328 32 (by decide +kernel)
private theorem signRange7360 : Checked (pieceOK sweep) 7360 7392 :=
  checked_range _ 7360 32 (by decide +kernel)
private theorem signRange7392 : Checked (pieceOK sweep) 7392 7424 :=
  checked_range _ 7392 32 (by decide +kernel)
private theorem signRange7424 : Checked (pieceOK sweep) 7424 7456 :=
  checked_range _ 7424 32 (by decide +kernel)
private theorem signRange7456 : Checked (pieceOK sweep) 7456 7488 :=
  checked_range _ 7456 32 (by decide +kernel)
private theorem signRange7488 : Checked (pieceOK sweep) 7488 7520 :=
  checked_range _ 7488 32 (by decide +kernel)
private theorem signRange7520 : Checked (pieceOK sweep) 7520 7552 :=
  checked_range _ 7520 32 (by decide +kernel)
private theorem signRange7552 : Checked (pieceOK sweep) 7552 7584 :=
  checked_range _ 7552 32 (by decide +kernel)
private theorem signRange7584 : Checked (pieceOK sweep) 7584 7616 :=
  checked_range _ 7584 32 (by decide +kernel)
private theorem signRange7616 : Checked (pieceOK sweep) 7616 7648 :=
  checked_range _ 7616 32 (by decide +kernel)
private theorem signRange7648 : Checked (pieceOK sweep) 7648 7680 :=
  checked_range _ 7648 32 (by decide +kernel)
private theorem signRange7680 : Checked (pieceOK sweep) 7680 7712 :=
  checked_range _ 7680 32 (by decide +kernel)
private theorem signRange7712 : Checked (pieceOK sweep) 7712 7744 :=
  checked_range _ 7712 32 (by decide +kernel)
private theorem signRange7744 : Checked (pieceOK sweep) 7744 7776 :=
  checked_range _ 7744 32 (by decide +kernel)
private theorem signRange7776 : Checked (pieceOK sweep) 7776 7808 :=
  checked_range _ 7776 32 (by decide +kernel)
private theorem signRange7808 : Checked (pieceOK sweep) 7808 7840 :=
  checked_range _ 7808 32 (by decide +kernel)
private theorem signRange7840 : Checked (pieceOK sweep) 7840 7872 :=
  checked_range _ 7840 32 (by decide +kernel)
private theorem signRange7872 : Checked (pieceOK sweep) 7872 7904 :=
  checked_range _ 7872 32 (by decide +kernel)
private theorem signRange7904 : Checked (pieceOK sweep) 7904 7936 :=
  checked_range _ 7904 32 (by decide +kernel)
private theorem signRange7936 : Checked (pieceOK sweep) 7936 7968 :=
  checked_range _ 7936 32 (by decide +kernel)
private theorem signRange7968 : Checked (pieceOK sweep) 7968 8000 :=
  checked_range _ 7968 32 (by decide +kernel)
private theorem signRange8000 : Checked (pieceOK sweep) 8000 8032 :=
  checked_range _ 8000 32 (by decide +kernel)
private theorem signRange8032 : Checked (pieceOK sweep) 8032 8064 :=
  checked_range _ 8032 32 (by decide +kernel)
private theorem signRange8064 : Checked (pieceOK sweep) 8064 8096 :=
  checked_range _ 8064 32 (by decide +kernel)
private theorem signRange8096 : Checked (pieceOK sweep) 8096 8128 :=
  checked_range _ 8096 32 (by decide +kernel)
private theorem signRange8128 : Checked (pieceOK sweep) 8128 8160 :=
  checked_range _ 8128 32 (by decide +kernel)
private theorem signRange8160 : Checked (pieceOK sweep) 8160 8192 :=
  checked_range _ 8160 32 (by decide +kernel)
theorem signBlock7 : Checked (pieceOK sweep) 7168 8192 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange7168 signRange7200) (Sweep.Checked.join signRange7232 signRange7264)) (Sweep.Checked.join (Sweep.Checked.join signRange7296 signRange7328) (Sweep.Checked.join signRange7360 signRange7392))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange7424 signRange7456) (Sweep.Checked.join signRange7488 signRange7520)) (Sweep.Checked.join (Sweep.Checked.join signRange7552 signRange7584) (Sweep.Checked.join signRange7616 signRange7648)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange7680 signRange7712) (Sweep.Checked.join signRange7744 signRange7776)) (Sweep.Checked.join (Sweep.Checked.join signRange7808 signRange7840) (Sweep.Checked.join signRange7872 signRange7904))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange7936 signRange7968) (Sweep.Checked.join signRange8000 signRange8032)) (Sweep.Checked.join (Sweep.Checked.join signRange8064 signRange8096) (Sweep.Checked.join signRange8128 signRange8160)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
