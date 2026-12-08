module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange38912 : Checked (pieceOK sweep) 38912 38944 :=
  checked_range _ 38912 32 (by decide +kernel)
private theorem signRange38944 : Checked (pieceOK sweep) 38944 38976 :=
  checked_range _ 38944 32 (by decide +kernel)
private theorem signRange38976 : Checked (pieceOK sweep) 38976 39008 :=
  checked_range _ 38976 32 (by decide +kernel)
private theorem signRange39008 : Checked (pieceOK sweep) 39008 39040 :=
  checked_range _ 39008 32 (by decide +kernel)
private theorem signRange39040 : Checked (pieceOK sweep) 39040 39072 :=
  checked_range _ 39040 32 (by decide +kernel)
private theorem signRange39072 : Checked (pieceOK sweep) 39072 39104 :=
  checked_range _ 39072 32 (by decide +kernel)
private theorem signRange39104 : Checked (pieceOK sweep) 39104 39136 :=
  checked_range _ 39104 32 (by decide +kernel)
private theorem signRange39136 : Checked (pieceOK sweep) 39136 39168 :=
  checked_range _ 39136 32 (by decide +kernel)
private theorem signRange39168 : Checked (pieceOK sweep) 39168 39200 :=
  checked_range _ 39168 32 (by decide +kernel)
private theorem signRange39200 : Checked (pieceOK sweep) 39200 39232 :=
  checked_range _ 39200 32 (by decide +kernel)
private theorem signRange39232 : Checked (pieceOK sweep) 39232 39264 :=
  checked_range _ 39232 32 (by decide +kernel)
private theorem signRange39264 : Checked (pieceOK sweep) 39264 39296 :=
  checked_range _ 39264 32 (by decide +kernel)
private theorem signRange39296 : Checked (pieceOK sweep) 39296 39328 :=
  checked_range _ 39296 32 (by decide +kernel)
private theorem signRange39328 : Checked (pieceOK sweep) 39328 39360 :=
  checked_range _ 39328 32 (by decide +kernel)
private theorem signRange39360 : Checked (pieceOK sweep) 39360 39392 :=
  checked_range _ 39360 32 (by decide +kernel)
private theorem signRange39392 : Checked (pieceOK sweep) 39392 39424 :=
  checked_range _ 39392 32 (by decide +kernel)
private theorem signRange39424 : Checked (pieceOK sweep) 39424 39456 :=
  checked_range _ 39424 32 (by decide +kernel)
private theorem signRange39456 : Checked (pieceOK sweep) 39456 39488 :=
  checked_range _ 39456 32 (by decide +kernel)
private theorem signRange39488 : Checked (pieceOK sweep) 39488 39520 :=
  checked_range _ 39488 32 (by decide +kernel)
private theorem signRange39520 : Checked (pieceOK sweep) 39520 39552 :=
  checked_range _ 39520 32 (by decide +kernel)
private theorem signRange39552 : Checked (pieceOK sweep) 39552 39584 :=
  checked_range _ 39552 32 (by decide +kernel)
private theorem signRange39584 : Checked (pieceOK sweep) 39584 39616 :=
  checked_range _ 39584 32 (by decide +kernel)
private theorem signRange39616 : Checked (pieceOK sweep) 39616 39648 :=
  checked_range _ 39616 32 (by decide +kernel)
private theorem signRange39648 : Checked (pieceOK sweep) 39648 39680 :=
  checked_range _ 39648 32 (by decide +kernel)
private theorem signRange39680 : Checked (pieceOK sweep) 39680 39712 :=
  checked_range _ 39680 32 (by decide +kernel)
private theorem signRange39712 : Checked (pieceOK sweep) 39712 39744 :=
  checked_range _ 39712 32 (by decide +kernel)
private theorem signRange39744 : Checked (pieceOK sweep) 39744 39776 :=
  checked_range _ 39744 32 (by decide +kernel)
private theorem signRange39776 : Checked (pieceOK sweep) 39776 39808 :=
  checked_range _ 39776 32 (by decide +kernel)
private theorem signRange39808 : Checked (pieceOK sweep) 39808 39840 :=
  checked_range _ 39808 32 (by decide +kernel)
private theorem signRange39840 : Checked (pieceOK sweep) 39840 39872 :=
  checked_range _ 39840 32 (by decide +kernel)
private theorem signRange39872 : Checked (pieceOK sweep) 39872 39904 :=
  checked_range _ 39872 32 (by decide +kernel)
private theorem signRange39904 : Checked (pieceOK sweep) 39904 39936 :=
  checked_range _ 39904 32 (by decide +kernel)
theorem signBlock38 : Checked (pieceOK sweep) 38912 39936 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange38912 signRange38944) (Sweep.Checked.join signRange38976 signRange39008)) (Sweep.Checked.join (Sweep.Checked.join signRange39040 signRange39072) (Sweep.Checked.join signRange39104 signRange39136))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange39168 signRange39200) (Sweep.Checked.join signRange39232 signRange39264)) (Sweep.Checked.join (Sweep.Checked.join signRange39296 signRange39328) (Sweep.Checked.join signRange39360 signRange39392)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange39424 signRange39456) (Sweep.Checked.join signRange39488 signRange39520)) (Sweep.Checked.join (Sweep.Checked.join signRange39552 signRange39584) (Sweep.Checked.join signRange39616 signRange39648))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange39680 signRange39712) (Sweep.Checked.join signRange39744 signRange39776)) (Sweep.Checked.join (Sweep.Checked.join signRange39808 signRange39840) (Sweep.Checked.join signRange39872 signRange39904)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
