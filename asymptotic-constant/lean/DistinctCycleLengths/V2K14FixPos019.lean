module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange19456 : Checked (pieceOK sweep) 19456 19488 :=
  checked_range _ 19456 32 (by decide +kernel)
private theorem signRange19488 : Checked (pieceOK sweep) 19488 19520 :=
  checked_range _ 19488 32 (by decide +kernel)
private theorem signRange19520 : Checked (pieceOK sweep) 19520 19552 :=
  checked_range _ 19520 32 (by decide +kernel)
private theorem signRange19552 : Checked (pieceOK sweep) 19552 19584 :=
  checked_range _ 19552 32 (by decide +kernel)
private theorem signRange19584 : Checked (pieceOK sweep) 19584 19616 :=
  checked_range _ 19584 32 (by decide +kernel)
private theorem signRange19616 : Checked (pieceOK sweep) 19616 19648 :=
  checked_range _ 19616 32 (by decide +kernel)
private theorem signRange19648 : Checked (pieceOK sweep) 19648 19680 :=
  checked_range _ 19648 32 (by decide +kernel)
private theorem signRange19680 : Checked (pieceOK sweep) 19680 19712 :=
  checked_range _ 19680 32 (by decide +kernel)
private theorem signRange19712 : Checked (pieceOK sweep) 19712 19744 :=
  checked_range _ 19712 32 (by decide +kernel)
private theorem signRange19744 : Checked (pieceOK sweep) 19744 19776 :=
  checked_range _ 19744 32 (by decide +kernel)
private theorem signRange19776 : Checked (pieceOK sweep) 19776 19808 :=
  checked_range _ 19776 32 (by decide +kernel)
private theorem signRange19808 : Checked (pieceOK sweep) 19808 19840 :=
  checked_range _ 19808 32 (by decide +kernel)
private theorem signRange19840 : Checked (pieceOK sweep) 19840 19872 :=
  checked_range _ 19840 32 (by decide +kernel)
private theorem signRange19872 : Checked (pieceOK sweep) 19872 19904 :=
  checked_range _ 19872 32 (by decide +kernel)
private theorem signRange19904 : Checked (pieceOK sweep) 19904 19936 :=
  checked_range _ 19904 32 (by decide +kernel)
private theorem signRange19936 : Checked (pieceOK sweep) 19936 19968 :=
  checked_range _ 19936 32 (by decide +kernel)
private theorem signRange19968 : Checked (pieceOK sweep) 19968 20000 :=
  checked_range _ 19968 32 (by decide +kernel)
private theorem signRange20000 : Checked (pieceOK sweep) 20000 20032 :=
  checked_range _ 20000 32 (by decide +kernel)
private theorem signRange20032 : Checked (pieceOK sweep) 20032 20064 :=
  checked_range _ 20032 32 (by decide +kernel)
private theorem signRange20064 : Checked (pieceOK sweep) 20064 20096 :=
  checked_range _ 20064 32 (by decide +kernel)
private theorem signRange20096 : Checked (pieceOK sweep) 20096 20128 :=
  checked_range _ 20096 32 (by decide +kernel)
private theorem signRange20128 : Checked (pieceOK sweep) 20128 20160 :=
  checked_range _ 20128 32 (by decide +kernel)
private theorem signRange20160 : Checked (pieceOK sweep) 20160 20192 :=
  checked_range _ 20160 32 (by decide +kernel)
private theorem signRange20192 : Checked (pieceOK sweep) 20192 20224 :=
  checked_range _ 20192 32 (by decide +kernel)
private theorem signRange20224 : Checked (pieceOK sweep) 20224 20256 :=
  checked_range _ 20224 32 (by decide +kernel)
private theorem signRange20256 : Checked (pieceOK sweep) 20256 20288 :=
  checked_range _ 20256 32 (by decide +kernel)
private theorem signRange20288 : Checked (pieceOK sweep) 20288 20320 :=
  checked_range _ 20288 32 (by decide +kernel)
private theorem signRange20320 : Checked (pieceOK sweep) 20320 20352 :=
  checked_range _ 20320 32 (by decide +kernel)
private theorem signRange20352 : Checked (pieceOK sweep) 20352 20384 :=
  checked_range _ 20352 32 (by decide +kernel)
private theorem signRange20384 : Checked (pieceOK sweep) 20384 20416 :=
  checked_range _ 20384 32 (by decide +kernel)
private theorem signRange20416 : Checked (pieceOK sweep) 20416 20448 :=
  checked_range _ 20416 32 (by decide +kernel)
private theorem signRange20448 : Checked (pieceOK sweep) 20448 20480 :=
  checked_range _ 20448 32 (by decide +kernel)
theorem signBlock19 : Checked (pieceOK sweep) 19456 20480 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange19456 signRange19488) (Sweep.Checked.join signRange19520 signRange19552)) (Sweep.Checked.join (Sweep.Checked.join signRange19584 signRange19616) (Sweep.Checked.join signRange19648 signRange19680))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange19712 signRange19744) (Sweep.Checked.join signRange19776 signRange19808)) (Sweep.Checked.join (Sweep.Checked.join signRange19840 signRange19872) (Sweep.Checked.join signRange19904 signRange19936)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange19968 signRange20000) (Sweep.Checked.join signRange20032 signRange20064)) (Sweep.Checked.join (Sweep.Checked.join signRange20096 signRange20128) (Sweep.Checked.join signRange20160 signRange20192))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange20224 signRange20256) (Sweep.Checked.join signRange20288 signRange20320)) (Sweep.Checked.join (Sweep.Checked.join signRange20352 signRange20384) (Sweep.Checked.join signRange20416 signRange20448)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
