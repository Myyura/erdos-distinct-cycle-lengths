module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange32768 : Checked (pieceOK sweep) 32768 32800 :=
  checked_range _ 32768 32 (by decide +kernel)
private theorem signRange32800 : Checked (pieceOK sweep) 32800 32832 :=
  checked_range _ 32800 32 (by decide +kernel)
private theorem signRange32832 : Checked (pieceOK sweep) 32832 32864 :=
  checked_range _ 32832 32 (by decide +kernel)
private theorem signRange32864 : Checked (pieceOK sweep) 32864 32896 :=
  checked_range _ 32864 32 (by decide +kernel)
private theorem signRange32896 : Checked (pieceOK sweep) 32896 32928 :=
  checked_range _ 32896 32 (by decide +kernel)
private theorem signRange32928 : Checked (pieceOK sweep) 32928 32960 :=
  checked_range _ 32928 32 (by decide +kernel)
private theorem signRange32960 : Checked (pieceOK sweep) 32960 32992 :=
  checked_range _ 32960 32 (by decide +kernel)
private theorem signRange32992 : Checked (pieceOK sweep) 32992 33024 :=
  checked_range _ 32992 32 (by decide +kernel)
private theorem signRange33024 : Checked (pieceOK sweep) 33024 33056 :=
  checked_range _ 33024 32 (by decide +kernel)
private theorem signRange33056 : Checked (pieceOK sweep) 33056 33088 :=
  checked_range _ 33056 32 (by decide +kernel)
private theorem signRange33088 : Checked (pieceOK sweep) 33088 33120 :=
  checked_range _ 33088 32 (by decide +kernel)
private theorem signRange33120 : Checked (pieceOK sweep) 33120 33152 :=
  checked_range _ 33120 32 (by decide +kernel)
private theorem signRange33152 : Checked (pieceOK sweep) 33152 33184 :=
  checked_range _ 33152 32 (by decide +kernel)
private theorem signRange33184 : Checked (pieceOK sweep) 33184 33216 :=
  checked_range _ 33184 32 (by decide +kernel)
private theorem signRange33216 : Checked (pieceOK sweep) 33216 33248 :=
  checked_range _ 33216 32 (by decide +kernel)
private theorem signRange33248 : Checked (pieceOK sweep) 33248 33280 :=
  checked_range _ 33248 32 (by decide +kernel)
private theorem signRange33280 : Checked (pieceOK sweep) 33280 33312 :=
  checked_range _ 33280 32 (by decide +kernel)
private theorem signRange33312 : Checked (pieceOK sweep) 33312 33344 :=
  checked_range _ 33312 32 (by decide +kernel)
private theorem signRange33344 : Checked (pieceOK sweep) 33344 33376 :=
  checked_range _ 33344 32 (by decide +kernel)
private theorem signRange33376 : Checked (pieceOK sweep) 33376 33408 :=
  checked_range _ 33376 32 (by decide +kernel)
private theorem signRange33408 : Checked (pieceOK sweep) 33408 33440 :=
  checked_range _ 33408 32 (by decide +kernel)
private theorem signRange33440 : Checked (pieceOK sweep) 33440 33472 :=
  checked_range _ 33440 32 (by decide +kernel)
private theorem signRange33472 : Checked (pieceOK sweep) 33472 33504 :=
  checked_range _ 33472 32 (by decide +kernel)
private theorem signRange33504 : Checked (pieceOK sweep) 33504 33536 :=
  checked_range _ 33504 32 (by decide +kernel)
private theorem signRange33536 : Checked (pieceOK sweep) 33536 33568 :=
  checked_range _ 33536 32 (by decide +kernel)
private theorem signRange33568 : Checked (pieceOK sweep) 33568 33600 :=
  checked_range _ 33568 32 (by decide +kernel)
private theorem signRange33600 : Checked (pieceOK sweep) 33600 33632 :=
  checked_range _ 33600 32 (by decide +kernel)
private theorem signRange33632 : Checked (pieceOK sweep) 33632 33664 :=
  checked_range _ 33632 32 (by decide +kernel)
private theorem signRange33664 : Checked (pieceOK sweep) 33664 33696 :=
  checked_range _ 33664 32 (by decide +kernel)
private theorem signRange33696 : Checked (pieceOK sweep) 33696 33728 :=
  checked_range _ 33696 32 (by decide +kernel)
private theorem signRange33728 : Checked (pieceOK sweep) 33728 33760 :=
  checked_range _ 33728 32 (by decide +kernel)
private theorem signRange33760 : Checked (pieceOK sweep) 33760 33792 :=
  checked_range _ 33760 32 (by decide +kernel)
theorem signBlock32 : Checked (pieceOK sweep) 32768 33792 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange32768 signRange32800) (Sweep.Checked.join signRange32832 signRange32864)) (Sweep.Checked.join (Sweep.Checked.join signRange32896 signRange32928) (Sweep.Checked.join signRange32960 signRange32992))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange33024 signRange33056) (Sweep.Checked.join signRange33088 signRange33120)) (Sweep.Checked.join (Sweep.Checked.join signRange33152 signRange33184) (Sweep.Checked.join signRange33216 signRange33248)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange33280 signRange33312) (Sweep.Checked.join signRange33344 signRange33376)) (Sweep.Checked.join (Sweep.Checked.join signRange33408 signRange33440) (Sweep.Checked.join signRange33472 signRange33504))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange33536 signRange33568) (Sweep.Checked.join signRange33600 signRange33632)) (Sweep.Checked.join (Sweep.Checked.join signRange33664 signRange33696) (Sweep.Checked.join signRange33728 signRange33760)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
