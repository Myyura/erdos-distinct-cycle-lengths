module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange99328 : Checked (pieceOK sweep) 99328 99360 :=
  checked_range _ 99328 32 (by decide +kernel)
private theorem signRange99360 : Checked (pieceOK sweep) 99360 99392 :=
  checked_range _ 99360 32 (by decide +kernel)
private theorem signRange99392 : Checked (pieceOK sweep) 99392 99424 :=
  checked_range _ 99392 32 (by decide +kernel)
private theorem signRange99424 : Checked (pieceOK sweep) 99424 99456 :=
  checked_range _ 99424 32 (by decide +kernel)
private theorem signRange99456 : Checked (pieceOK sweep) 99456 99488 :=
  checked_range _ 99456 32 (by decide +kernel)
private theorem signRange99488 : Checked (pieceOK sweep) 99488 99520 :=
  checked_range _ 99488 32 (by decide +kernel)
private theorem signRange99520 : Checked (pieceOK sweep) 99520 99552 :=
  checked_range _ 99520 32 (by decide +kernel)
private theorem signRange99552 : Checked (pieceOK sweep) 99552 99584 :=
  checked_range _ 99552 32 (by decide +kernel)
private theorem signRange99584 : Checked (pieceOK sweep) 99584 99616 :=
  checked_range _ 99584 32 (by decide +kernel)
private theorem signRange99616 : Checked (pieceOK sweep) 99616 99648 :=
  checked_range _ 99616 32 (by decide +kernel)
private theorem signRange99648 : Checked (pieceOK sweep) 99648 99680 :=
  checked_range _ 99648 32 (by decide +kernel)
private theorem signRange99680 : Checked (pieceOK sweep) 99680 99712 :=
  checked_range _ 99680 32 (by decide +kernel)
private theorem signRange99712 : Checked (pieceOK sweep) 99712 99744 :=
  checked_range _ 99712 32 (by decide +kernel)
private theorem signRange99744 : Checked (pieceOK sweep) 99744 99776 :=
  checked_range _ 99744 32 (by decide +kernel)
private theorem signRange99776 : Checked (pieceOK sweep) 99776 99808 :=
  checked_range _ 99776 32 (by decide +kernel)
private theorem signRange99808 : Checked (pieceOK sweep) 99808 99840 :=
  checked_range _ 99808 32 (by decide +kernel)
private theorem signRange99840 : Checked (pieceOK sweep) 99840 99872 :=
  checked_range _ 99840 32 (by decide +kernel)
private theorem signRange99872 : Checked (pieceOK sweep) 99872 99904 :=
  checked_range _ 99872 32 (by decide +kernel)
private theorem signRange99904 : Checked (pieceOK sweep) 99904 99936 :=
  checked_range _ 99904 32 (by decide +kernel)
private theorem signRange99936 : Checked (pieceOK sweep) 99936 99968 :=
  checked_range _ 99936 32 (by decide +kernel)
private theorem signRange99968 : Checked (pieceOK sweep) 99968 100000 :=
  checked_range _ 99968 32 (by decide +kernel)
private theorem signRange100000 : Checked (pieceOK sweep) 100000 100032 :=
  checked_range _ 100000 32 (by decide +kernel)
private theorem signRange100032 : Checked (pieceOK sweep) 100032 100064 :=
  checked_range _ 100032 32 (by decide +kernel)
private theorem signRange100064 : Checked (pieceOK sweep) 100064 100096 :=
  checked_range _ 100064 32 (by decide +kernel)
private theorem signRange100096 : Checked (pieceOK sweep) 100096 100128 :=
  checked_range _ 100096 32 (by decide +kernel)
private theorem signRange100128 : Checked (pieceOK sweep) 100128 100160 :=
  checked_range _ 100128 32 (by decide +kernel)
private theorem signRange100160 : Checked (pieceOK sweep) 100160 100181 :=
  checked_range _ 100160 21 (by decide +kernel)
theorem signBlock97 : Checked (pieceOK sweep) 99328 100181 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange99328 (Sweep.Checked.join signRange99360 signRange99392)) (Sweep.Checked.join signRange99424 (Sweep.Checked.join signRange99456 signRange99488))) (Sweep.Checked.join (Sweep.Checked.join signRange99520 (Sweep.Checked.join signRange99552 signRange99584)) (Sweep.Checked.join (Sweep.Checked.join signRange99616 signRange99648) (Sweep.Checked.join signRange99680 signRange99712)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange99744 (Sweep.Checked.join signRange99776 signRange99808)) (Sweep.Checked.join (Sweep.Checked.join signRange99840 signRange99872) (Sweep.Checked.join signRange99904 signRange99936))) (Sweep.Checked.join (Sweep.Checked.join signRange99968 (Sweep.Checked.join signRange100000 signRange100032)) (Sweep.Checked.join (Sweep.Checked.join signRange100064 signRange100096) (Sweep.Checked.join signRange100128 signRange100160)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
