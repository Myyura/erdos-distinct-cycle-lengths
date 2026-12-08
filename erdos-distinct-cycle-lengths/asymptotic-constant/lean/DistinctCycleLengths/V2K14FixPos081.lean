module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange82944 : Checked (pieceOK sweep) 82944 82976 :=
  checked_range _ 82944 32 (by decide +kernel)
private theorem signRange82976 : Checked (pieceOK sweep) 82976 83008 :=
  checked_range _ 82976 32 (by decide +kernel)
private theorem signRange83008 : Checked (pieceOK sweep) 83008 83040 :=
  checked_range _ 83008 32 (by decide +kernel)
private theorem signRange83040 : Checked (pieceOK sweep) 83040 83072 :=
  checked_range _ 83040 32 (by decide +kernel)
private theorem signRange83072 : Checked (pieceOK sweep) 83072 83104 :=
  checked_range _ 83072 32 (by decide +kernel)
private theorem signRange83104 : Checked (pieceOK sweep) 83104 83136 :=
  checked_range _ 83104 32 (by decide +kernel)
private theorem signRange83136 : Checked (pieceOK sweep) 83136 83168 :=
  checked_range _ 83136 32 (by decide +kernel)
private theorem signRange83168 : Checked (pieceOK sweep) 83168 83200 :=
  checked_range _ 83168 32 (by decide +kernel)
private theorem signRange83200 : Checked (pieceOK sweep) 83200 83232 :=
  checked_range _ 83200 32 (by decide +kernel)
private theorem signRange83232 : Checked (pieceOK sweep) 83232 83264 :=
  checked_range _ 83232 32 (by decide +kernel)
private theorem signRange83264 : Checked (pieceOK sweep) 83264 83296 :=
  checked_range _ 83264 32 (by decide +kernel)
private theorem signRange83296 : Checked (pieceOK sweep) 83296 83328 :=
  checked_range _ 83296 32 (by decide +kernel)
private theorem signRange83328 : Checked (pieceOK sweep) 83328 83360 :=
  checked_range _ 83328 32 (by decide +kernel)
private theorem signRange83360 : Checked (pieceOK sweep) 83360 83392 :=
  checked_range _ 83360 32 (by decide +kernel)
private theorem signRange83392 : Checked (pieceOK sweep) 83392 83424 :=
  checked_range _ 83392 32 (by decide +kernel)
private theorem signRange83424 : Checked (pieceOK sweep) 83424 83456 :=
  checked_range _ 83424 32 (by decide +kernel)
private theorem signRange83456 : Checked (pieceOK sweep) 83456 83488 :=
  checked_range _ 83456 32 (by decide +kernel)
private theorem signRange83488 : Checked (pieceOK sweep) 83488 83520 :=
  checked_range _ 83488 32 (by decide +kernel)
private theorem signRange83520 : Checked (pieceOK sweep) 83520 83552 :=
  checked_range _ 83520 32 (by decide +kernel)
private theorem signRange83552 : Checked (pieceOK sweep) 83552 83584 :=
  checked_range _ 83552 32 (by decide +kernel)
private theorem signRange83584 : Checked (pieceOK sweep) 83584 83616 :=
  checked_range _ 83584 32 (by decide +kernel)
private theorem signRange83616 : Checked (pieceOK sweep) 83616 83648 :=
  checked_range _ 83616 32 (by decide +kernel)
private theorem signRange83648 : Checked (pieceOK sweep) 83648 83680 :=
  checked_range _ 83648 32 (by decide +kernel)
private theorem signRange83680 : Checked (pieceOK sweep) 83680 83712 :=
  checked_range _ 83680 32 (by decide +kernel)
private theorem signRange83712 : Checked (pieceOK sweep) 83712 83744 :=
  checked_range _ 83712 32 (by decide +kernel)
private theorem signRange83744 : Checked (pieceOK sweep) 83744 83776 :=
  checked_range _ 83744 32 (by decide +kernel)
private theorem signRange83776 : Checked (pieceOK sweep) 83776 83808 :=
  checked_range _ 83776 32 (by decide +kernel)
private theorem signRange83808 : Checked (pieceOK sweep) 83808 83840 :=
  checked_range _ 83808 32 (by decide +kernel)
private theorem signRange83840 : Checked (pieceOK sweep) 83840 83872 :=
  checked_range _ 83840 32 (by decide +kernel)
private theorem signRange83872 : Checked (pieceOK sweep) 83872 83904 :=
  checked_range _ 83872 32 (by decide +kernel)
private theorem signRange83904 : Checked (pieceOK sweep) 83904 83936 :=
  checked_range _ 83904 32 (by decide +kernel)
private theorem signRange83936 : Checked (pieceOK sweep) 83936 83968 :=
  checked_range _ 83936 32 (by decide +kernel)
theorem signBlock81 : Checked (pieceOK sweep) 82944 83968 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange82944 signRange82976) (Sweep.Checked.join signRange83008 signRange83040)) (Sweep.Checked.join (Sweep.Checked.join signRange83072 signRange83104) (Sweep.Checked.join signRange83136 signRange83168))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange83200 signRange83232) (Sweep.Checked.join signRange83264 signRange83296)) (Sweep.Checked.join (Sweep.Checked.join signRange83328 signRange83360) (Sweep.Checked.join signRange83392 signRange83424)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange83456 signRange83488) (Sweep.Checked.join signRange83520 signRange83552)) (Sweep.Checked.join (Sweep.Checked.join signRange83584 signRange83616) (Sweep.Checked.join signRange83648 signRange83680))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange83712 signRange83744) (Sweep.Checked.join signRange83776 signRange83808)) (Sweep.Checked.join (Sweep.Checked.join signRange83840 signRange83872) (Sweep.Checked.join signRange83904 signRange83936)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
