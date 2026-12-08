module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange80896 : Checked (pieceOK sweep) 80896 80928 :=
  checked_range _ 80896 32 (by decide +kernel)
private theorem signRange80928 : Checked (pieceOK sweep) 80928 80960 :=
  checked_range _ 80928 32 (by decide +kernel)
private theorem signRange80960 : Checked (pieceOK sweep) 80960 80992 :=
  checked_range _ 80960 32 (by decide +kernel)
private theorem signRange80992 : Checked (pieceOK sweep) 80992 81024 :=
  checked_range _ 80992 32 (by decide +kernel)
private theorem signRange81024 : Checked (pieceOK sweep) 81024 81056 :=
  checked_range _ 81024 32 (by decide +kernel)
private theorem signRange81056 : Checked (pieceOK sweep) 81056 81088 :=
  checked_range _ 81056 32 (by decide +kernel)
private theorem signRange81088 : Checked (pieceOK sweep) 81088 81120 :=
  checked_range _ 81088 32 (by decide +kernel)
private theorem signRange81120 : Checked (pieceOK sweep) 81120 81152 :=
  checked_range _ 81120 32 (by decide +kernel)
private theorem signRange81152 : Checked (pieceOK sweep) 81152 81184 :=
  checked_range _ 81152 32 (by decide +kernel)
private theorem signRange81184 : Checked (pieceOK sweep) 81184 81216 :=
  checked_range _ 81184 32 (by decide +kernel)
private theorem signRange81216 : Checked (pieceOK sweep) 81216 81248 :=
  checked_range _ 81216 32 (by decide +kernel)
private theorem signRange81248 : Checked (pieceOK sweep) 81248 81280 :=
  checked_range _ 81248 32 (by decide +kernel)
private theorem signRange81280 : Checked (pieceOK sweep) 81280 81312 :=
  checked_range _ 81280 32 (by decide +kernel)
private theorem signRange81312 : Checked (pieceOK sweep) 81312 81344 :=
  checked_range _ 81312 32 (by decide +kernel)
private theorem signRange81344 : Checked (pieceOK sweep) 81344 81376 :=
  checked_range _ 81344 32 (by decide +kernel)
private theorem signRange81376 : Checked (pieceOK sweep) 81376 81408 :=
  checked_range _ 81376 32 (by decide +kernel)
private theorem signRange81408 : Checked (pieceOK sweep) 81408 81440 :=
  checked_range _ 81408 32 (by decide +kernel)
private theorem signRange81440 : Checked (pieceOK sweep) 81440 81472 :=
  checked_range _ 81440 32 (by decide +kernel)
private theorem signRange81472 : Checked (pieceOK sweep) 81472 81504 :=
  checked_range _ 81472 32 (by decide +kernel)
private theorem signRange81504 : Checked (pieceOK sweep) 81504 81536 :=
  checked_range _ 81504 32 (by decide +kernel)
private theorem signRange81536 : Checked (pieceOK sweep) 81536 81568 :=
  checked_range _ 81536 32 (by decide +kernel)
private theorem signRange81568 : Checked (pieceOK sweep) 81568 81600 :=
  checked_range _ 81568 32 (by decide +kernel)
private theorem signRange81600 : Checked (pieceOK sweep) 81600 81632 :=
  checked_range _ 81600 32 (by decide +kernel)
private theorem signRange81632 : Checked (pieceOK sweep) 81632 81664 :=
  checked_range _ 81632 32 (by decide +kernel)
private theorem signRange81664 : Checked (pieceOK sweep) 81664 81696 :=
  checked_range _ 81664 32 (by decide +kernel)
private theorem signRange81696 : Checked (pieceOK sweep) 81696 81728 :=
  checked_range _ 81696 32 (by decide +kernel)
private theorem signRange81728 : Checked (pieceOK sweep) 81728 81760 :=
  checked_range _ 81728 32 (by decide +kernel)
private theorem signRange81760 : Checked (pieceOK sweep) 81760 81792 :=
  checked_range _ 81760 32 (by decide +kernel)
private theorem signRange81792 : Checked (pieceOK sweep) 81792 81824 :=
  checked_range _ 81792 32 (by decide +kernel)
private theorem signRange81824 : Checked (pieceOK sweep) 81824 81856 :=
  checked_range _ 81824 32 (by decide +kernel)
private theorem signRange81856 : Checked (pieceOK sweep) 81856 81888 :=
  checked_range _ 81856 32 (by decide +kernel)
private theorem signRange81888 : Checked (pieceOK sweep) 81888 81920 :=
  checked_range _ 81888 32 (by decide +kernel)
theorem signBlock79 : Checked (pieceOK sweep) 80896 81920 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange80896 signRange80928) (Sweep.Checked.join signRange80960 signRange80992)) (Sweep.Checked.join (Sweep.Checked.join signRange81024 signRange81056) (Sweep.Checked.join signRange81088 signRange81120))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange81152 signRange81184) (Sweep.Checked.join signRange81216 signRange81248)) (Sweep.Checked.join (Sweep.Checked.join signRange81280 signRange81312) (Sweep.Checked.join signRange81344 signRange81376)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange81408 signRange81440) (Sweep.Checked.join signRange81472 signRange81504)) (Sweep.Checked.join (Sweep.Checked.join signRange81536 signRange81568) (Sweep.Checked.join signRange81600 signRange81632))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange81664 signRange81696) (Sweep.Checked.join signRange81728 signRange81760)) (Sweep.Checked.join (Sweep.Checked.join signRange81792 signRange81824) (Sweep.Checked.join signRange81856 signRange81888)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
