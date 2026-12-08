module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange71680 : Checked (pieceOK sweep) 71680 71712 :=
  checked_range _ 71680 32 (by decide +kernel)
private theorem signRange71712 : Checked (pieceOK sweep) 71712 71744 :=
  checked_range _ 71712 32 (by decide +kernel)
private theorem signRange71744 : Checked (pieceOK sweep) 71744 71776 :=
  checked_range _ 71744 32 (by decide +kernel)
private theorem signRange71776 : Checked (pieceOK sweep) 71776 71808 :=
  checked_range _ 71776 32 (by decide +kernel)
private theorem signRange71808 : Checked (pieceOK sweep) 71808 71840 :=
  checked_range _ 71808 32 (by decide +kernel)
private theorem signRange71840 : Checked (pieceOK sweep) 71840 71872 :=
  checked_range _ 71840 32 (by decide +kernel)
private theorem signRange71872 : Checked (pieceOK sweep) 71872 71904 :=
  checked_range _ 71872 32 (by decide +kernel)
private theorem signRange71904 : Checked (pieceOK sweep) 71904 71936 :=
  checked_range _ 71904 32 (by decide +kernel)
private theorem signRange71936 : Checked (pieceOK sweep) 71936 71968 :=
  checked_range _ 71936 32 (by decide +kernel)
private theorem signRange71968 : Checked (pieceOK sweep) 71968 72000 :=
  checked_range _ 71968 32 (by decide +kernel)
private theorem signRange72000 : Checked (pieceOK sweep) 72000 72032 :=
  checked_range _ 72000 32 (by decide +kernel)
private theorem signRange72032 : Checked (pieceOK sweep) 72032 72064 :=
  checked_range _ 72032 32 (by decide +kernel)
private theorem signRange72064 : Checked (pieceOK sweep) 72064 72096 :=
  checked_range _ 72064 32 (by decide +kernel)
private theorem signRange72096 : Checked (pieceOK sweep) 72096 72128 :=
  checked_range _ 72096 32 (by decide +kernel)
private theorem signRange72128 : Checked (pieceOK sweep) 72128 72160 :=
  checked_range _ 72128 32 (by decide +kernel)
private theorem signRange72160 : Checked (pieceOK sweep) 72160 72192 :=
  checked_range _ 72160 32 (by decide +kernel)
private theorem signRange72192 : Checked (pieceOK sweep) 72192 72224 :=
  checked_range _ 72192 32 (by decide +kernel)
private theorem signRange72224 : Checked (pieceOK sweep) 72224 72256 :=
  checked_range _ 72224 32 (by decide +kernel)
private theorem signRange72256 : Checked (pieceOK sweep) 72256 72288 :=
  checked_range _ 72256 32 (by decide +kernel)
private theorem signRange72288 : Checked (pieceOK sweep) 72288 72320 :=
  checked_range _ 72288 32 (by decide +kernel)
private theorem signRange72320 : Checked (pieceOK sweep) 72320 72352 :=
  checked_range _ 72320 32 (by decide +kernel)
private theorem signRange72352 : Checked (pieceOK sweep) 72352 72384 :=
  checked_range _ 72352 32 (by decide +kernel)
private theorem signRange72384 : Checked (pieceOK sweep) 72384 72416 :=
  checked_range _ 72384 32 (by decide +kernel)
private theorem signRange72416 : Checked (pieceOK sweep) 72416 72448 :=
  checked_range _ 72416 32 (by decide +kernel)
private theorem signRange72448 : Checked (pieceOK sweep) 72448 72480 :=
  checked_range _ 72448 32 (by decide +kernel)
private theorem signRange72480 : Checked (pieceOK sweep) 72480 72512 :=
  checked_range _ 72480 32 (by decide +kernel)
private theorem signRange72512 : Checked (pieceOK sweep) 72512 72544 :=
  checked_range _ 72512 32 (by decide +kernel)
private theorem signRange72544 : Checked (pieceOK sweep) 72544 72576 :=
  checked_range _ 72544 32 (by decide +kernel)
private theorem signRange72576 : Checked (pieceOK sweep) 72576 72608 :=
  checked_range _ 72576 32 (by decide +kernel)
private theorem signRange72608 : Checked (pieceOK sweep) 72608 72640 :=
  checked_range _ 72608 32 (by decide +kernel)
private theorem signRange72640 : Checked (pieceOK sweep) 72640 72672 :=
  checked_range _ 72640 32 (by decide +kernel)
private theorem signRange72672 : Checked (pieceOK sweep) 72672 72704 :=
  checked_range _ 72672 32 (by decide +kernel)
theorem signBlock70 : Checked (pieceOK sweep) 71680 72704 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange71680 signRange71712) (Sweep.Checked.join signRange71744 signRange71776)) (Sweep.Checked.join (Sweep.Checked.join signRange71808 signRange71840) (Sweep.Checked.join signRange71872 signRange71904))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange71936 signRange71968) (Sweep.Checked.join signRange72000 signRange72032)) (Sweep.Checked.join (Sweep.Checked.join signRange72064 signRange72096) (Sweep.Checked.join signRange72128 signRange72160)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange72192 signRange72224) (Sweep.Checked.join signRange72256 signRange72288)) (Sweep.Checked.join (Sweep.Checked.join signRange72320 signRange72352) (Sweep.Checked.join signRange72384 signRange72416))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange72448 signRange72480) (Sweep.Checked.join signRange72512 signRange72544)) (Sweep.Checked.join (Sweep.Checked.join signRange72576 signRange72608) (Sweep.Checked.join signRange72640 signRange72672)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
