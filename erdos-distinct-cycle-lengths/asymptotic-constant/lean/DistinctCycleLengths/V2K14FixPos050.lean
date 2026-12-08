module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange51200 : Checked (pieceOK sweep) 51200 51232 :=
  checked_range _ 51200 32 (by decide +kernel)
private theorem signRange51232 : Checked (pieceOK sweep) 51232 51264 :=
  checked_range _ 51232 32 (by decide +kernel)
private theorem signRange51264 : Checked (pieceOK sweep) 51264 51296 :=
  checked_range _ 51264 32 (by decide +kernel)
private theorem signRange51296 : Checked (pieceOK sweep) 51296 51328 :=
  checked_range _ 51296 32 (by decide +kernel)
private theorem signRange51328 : Checked (pieceOK sweep) 51328 51360 :=
  checked_range _ 51328 32 (by decide +kernel)
private theorem signRange51360 : Checked (pieceOK sweep) 51360 51392 :=
  checked_range _ 51360 32 (by decide +kernel)
private theorem signRange51392 : Checked (pieceOK sweep) 51392 51424 :=
  checked_range _ 51392 32 (by decide +kernel)
private theorem signRange51424 : Checked (pieceOK sweep) 51424 51456 :=
  checked_range _ 51424 32 (by decide +kernel)
private theorem signRange51456 : Checked (pieceOK sweep) 51456 51488 :=
  checked_range _ 51456 32 (by decide +kernel)
private theorem signRange51488 : Checked (pieceOK sweep) 51488 51520 :=
  checked_range _ 51488 32 (by decide +kernel)
private theorem signRange51520 : Checked (pieceOK sweep) 51520 51552 :=
  checked_range _ 51520 32 (by decide +kernel)
private theorem signRange51552 : Checked (pieceOK sweep) 51552 51584 :=
  checked_range _ 51552 32 (by decide +kernel)
private theorem signRange51584 : Checked (pieceOK sweep) 51584 51616 :=
  checked_range _ 51584 32 (by decide +kernel)
private theorem signRange51616 : Checked (pieceOK sweep) 51616 51648 :=
  checked_range _ 51616 32 (by decide +kernel)
private theorem signRange51648 : Checked (pieceOK sweep) 51648 51680 :=
  checked_range _ 51648 32 (by decide +kernel)
private theorem signRange51680 : Checked (pieceOK sweep) 51680 51712 :=
  checked_range _ 51680 32 (by decide +kernel)
private theorem signRange51712 : Checked (pieceOK sweep) 51712 51744 :=
  checked_range _ 51712 32 (by decide +kernel)
private theorem signRange51744 : Checked (pieceOK sweep) 51744 51776 :=
  checked_range _ 51744 32 (by decide +kernel)
private theorem signRange51776 : Checked (pieceOK sweep) 51776 51808 :=
  checked_range _ 51776 32 (by decide +kernel)
private theorem signRange51808 : Checked (pieceOK sweep) 51808 51840 :=
  checked_range _ 51808 32 (by decide +kernel)
private theorem signRange51840 : Checked (pieceOK sweep) 51840 51872 :=
  checked_range _ 51840 32 (by decide +kernel)
private theorem signRange51872 : Checked (pieceOK sweep) 51872 51904 :=
  checked_range _ 51872 32 (by decide +kernel)
private theorem signRange51904 : Checked (pieceOK sweep) 51904 51936 :=
  checked_range _ 51904 32 (by decide +kernel)
private theorem signRange51936 : Checked (pieceOK sweep) 51936 51968 :=
  checked_range _ 51936 32 (by decide +kernel)
private theorem signRange51968 : Checked (pieceOK sweep) 51968 52000 :=
  checked_range _ 51968 32 (by decide +kernel)
private theorem signRange52000 : Checked (pieceOK sweep) 52000 52032 :=
  checked_range _ 52000 32 (by decide +kernel)
private theorem signRange52032 : Checked (pieceOK sweep) 52032 52064 :=
  checked_range _ 52032 32 (by decide +kernel)
private theorem signRange52064 : Checked (pieceOK sweep) 52064 52096 :=
  checked_range _ 52064 32 (by decide +kernel)
private theorem signRange52096 : Checked (pieceOK sweep) 52096 52128 :=
  checked_range _ 52096 32 (by decide +kernel)
private theorem signRange52128 : Checked (pieceOK sweep) 52128 52160 :=
  checked_range _ 52128 32 (by decide +kernel)
private theorem signRange52160 : Checked (pieceOK sweep) 52160 52192 :=
  checked_range _ 52160 32 (by decide +kernel)
private theorem signRange52192 : Checked (pieceOK sweep) 52192 52224 :=
  checked_range _ 52192 32 (by decide +kernel)
theorem signBlock50 : Checked (pieceOK sweep) 51200 52224 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange51200 signRange51232) (Sweep.Checked.join signRange51264 signRange51296)) (Sweep.Checked.join (Sweep.Checked.join signRange51328 signRange51360) (Sweep.Checked.join signRange51392 signRange51424))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange51456 signRange51488) (Sweep.Checked.join signRange51520 signRange51552)) (Sweep.Checked.join (Sweep.Checked.join signRange51584 signRange51616) (Sweep.Checked.join signRange51648 signRange51680)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange51712 signRange51744) (Sweep.Checked.join signRange51776 signRange51808)) (Sweep.Checked.join (Sweep.Checked.join signRange51840 signRange51872) (Sweep.Checked.join signRange51904 signRange51936))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange51968 signRange52000) (Sweep.Checked.join signRange52032 signRange52064)) (Sweep.Checked.join (Sweep.Checked.join signRange52096 signRange52128) (Sweep.Checked.join signRange52160 signRange52192)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
