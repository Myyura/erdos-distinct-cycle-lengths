module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange15360 : Checked (pieceOK sweep) 15360 15392 :=
  checked_range _ 15360 32 (by decide +kernel)
private theorem signRange15392 : Checked (pieceOK sweep) 15392 15424 :=
  checked_range _ 15392 32 (by decide +kernel)
private theorem signRange15424 : Checked (pieceOK sweep) 15424 15456 :=
  checked_range _ 15424 32 (by decide +kernel)
private theorem signRange15456 : Checked (pieceOK sweep) 15456 15488 :=
  checked_range _ 15456 32 (by decide +kernel)
private theorem signRange15488 : Checked (pieceOK sweep) 15488 15520 :=
  checked_range _ 15488 32 (by decide +kernel)
private theorem signRange15520 : Checked (pieceOK sweep) 15520 15552 :=
  checked_range _ 15520 32 (by decide +kernel)
private theorem signRange15552 : Checked (pieceOK sweep) 15552 15584 :=
  checked_range _ 15552 32 (by decide +kernel)
private theorem signRange15584 : Checked (pieceOK sweep) 15584 15616 :=
  checked_range _ 15584 32 (by decide +kernel)
private theorem signRange15616 : Checked (pieceOK sweep) 15616 15648 :=
  checked_range _ 15616 32 (by decide +kernel)
private theorem signRange15648 : Checked (pieceOK sweep) 15648 15680 :=
  checked_range _ 15648 32 (by decide +kernel)
private theorem signRange15680 : Checked (pieceOK sweep) 15680 15712 :=
  checked_range _ 15680 32 (by decide +kernel)
private theorem signRange15712 : Checked (pieceOK sweep) 15712 15744 :=
  checked_range _ 15712 32 (by decide +kernel)
private theorem signRange15744 : Checked (pieceOK sweep) 15744 15776 :=
  checked_range _ 15744 32 (by decide +kernel)
private theorem signRange15776 : Checked (pieceOK sweep) 15776 15808 :=
  checked_range _ 15776 32 (by decide +kernel)
private theorem signRange15808 : Checked (pieceOK sweep) 15808 15840 :=
  checked_range _ 15808 32 (by decide +kernel)
private theorem signRange15840 : Checked (pieceOK sweep) 15840 15872 :=
  checked_range _ 15840 32 (by decide +kernel)
private theorem signRange15872 : Checked (pieceOK sweep) 15872 15904 :=
  checked_range _ 15872 32 (by decide +kernel)
private theorem signRange15904 : Checked (pieceOK sweep) 15904 15936 :=
  checked_range _ 15904 32 (by decide +kernel)
private theorem signRange15936 : Checked (pieceOK sweep) 15936 15968 :=
  checked_range _ 15936 32 (by decide +kernel)
private theorem signRange15968 : Checked (pieceOK sweep) 15968 16000 :=
  checked_range _ 15968 32 (by decide +kernel)
private theorem signRange16000 : Checked (pieceOK sweep) 16000 16032 :=
  checked_range _ 16000 32 (by decide +kernel)
private theorem signRange16032 : Checked (pieceOK sweep) 16032 16064 :=
  checked_range _ 16032 32 (by decide +kernel)
private theorem signRange16064 : Checked (pieceOK sweep) 16064 16096 :=
  checked_range _ 16064 32 (by decide +kernel)
private theorem signRange16096 : Checked (pieceOK sweep) 16096 16128 :=
  checked_range _ 16096 32 (by decide +kernel)
private theorem signRange16128 : Checked (pieceOK sweep) 16128 16160 :=
  checked_range _ 16128 32 (by decide +kernel)
private theorem signRange16160 : Checked (pieceOK sweep) 16160 16192 :=
  checked_range _ 16160 32 (by decide +kernel)
private theorem signRange16192 : Checked (pieceOK sweep) 16192 16224 :=
  checked_range _ 16192 32 (by decide +kernel)
private theorem signRange16224 : Checked (pieceOK sweep) 16224 16256 :=
  checked_range _ 16224 32 (by decide +kernel)
private theorem signRange16256 : Checked (pieceOK sweep) 16256 16288 :=
  checked_range _ 16256 32 (by decide +kernel)
private theorem signRange16288 : Checked (pieceOK sweep) 16288 16320 :=
  checked_range _ 16288 32 (by decide +kernel)
private theorem signRange16320 : Checked (pieceOK sweep) 16320 16352 :=
  checked_range _ 16320 32 (by decide +kernel)
private theorem signRange16352 : Checked (pieceOK sweep) 16352 16384 :=
  checked_range _ 16352 32 (by decide +kernel)
theorem signBlock15 : Checked (pieceOK sweep) 15360 16384 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange15360 signRange15392) (Sweep.Checked.join signRange15424 signRange15456)) (Sweep.Checked.join (Sweep.Checked.join signRange15488 signRange15520) (Sweep.Checked.join signRange15552 signRange15584))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange15616 signRange15648) (Sweep.Checked.join signRange15680 signRange15712)) (Sweep.Checked.join (Sweep.Checked.join signRange15744 signRange15776) (Sweep.Checked.join signRange15808 signRange15840)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange15872 signRange15904) (Sweep.Checked.join signRange15936 signRange15968)) (Sweep.Checked.join (Sweep.Checked.join signRange16000 signRange16032) (Sweep.Checked.join signRange16064 signRange16096))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange16128 signRange16160) (Sweep.Checked.join signRange16192 signRange16224)) (Sweep.Checked.join (Sweep.Checked.join signRange16256 signRange16288) (Sweep.Checked.join signRange16320 signRange16352)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
