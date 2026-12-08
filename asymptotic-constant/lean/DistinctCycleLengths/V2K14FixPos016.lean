module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange16384 : Checked (pieceOK sweep) 16384 16416 :=
  checked_range _ 16384 32 (by decide +kernel)
private theorem signRange16416 : Checked (pieceOK sweep) 16416 16448 :=
  checked_range _ 16416 32 (by decide +kernel)
private theorem signRange16448 : Checked (pieceOK sweep) 16448 16480 :=
  checked_range _ 16448 32 (by decide +kernel)
private theorem signRange16480 : Checked (pieceOK sweep) 16480 16512 :=
  checked_range _ 16480 32 (by decide +kernel)
private theorem signRange16512 : Checked (pieceOK sweep) 16512 16544 :=
  checked_range _ 16512 32 (by decide +kernel)
private theorem signRange16544 : Checked (pieceOK sweep) 16544 16576 :=
  checked_range _ 16544 32 (by decide +kernel)
private theorem signRange16576 : Checked (pieceOK sweep) 16576 16608 :=
  checked_range _ 16576 32 (by decide +kernel)
private theorem signRange16608 : Checked (pieceOK sweep) 16608 16640 :=
  checked_range _ 16608 32 (by decide +kernel)
private theorem signRange16640 : Checked (pieceOK sweep) 16640 16672 :=
  checked_range _ 16640 32 (by decide +kernel)
private theorem signRange16672 : Checked (pieceOK sweep) 16672 16704 :=
  checked_range _ 16672 32 (by decide +kernel)
private theorem signRange16704 : Checked (pieceOK sweep) 16704 16736 :=
  checked_range _ 16704 32 (by decide +kernel)
private theorem signRange16736 : Checked (pieceOK sweep) 16736 16768 :=
  checked_range _ 16736 32 (by decide +kernel)
private theorem signRange16768 : Checked (pieceOK sweep) 16768 16800 :=
  checked_range _ 16768 32 (by decide +kernel)
private theorem signRange16800 : Checked (pieceOK sweep) 16800 16832 :=
  checked_range _ 16800 32 (by decide +kernel)
private theorem signRange16832 : Checked (pieceOK sweep) 16832 16864 :=
  checked_range _ 16832 32 (by decide +kernel)
private theorem signRange16864 : Checked (pieceOK sweep) 16864 16896 :=
  checked_range _ 16864 32 (by decide +kernel)
private theorem signRange16896 : Checked (pieceOK sweep) 16896 16928 :=
  checked_range _ 16896 32 (by decide +kernel)
private theorem signRange16928 : Checked (pieceOK sweep) 16928 16960 :=
  checked_range _ 16928 32 (by decide +kernel)
private theorem signRange16960 : Checked (pieceOK sweep) 16960 16992 :=
  checked_range _ 16960 32 (by decide +kernel)
private theorem signRange16992 : Checked (pieceOK sweep) 16992 17024 :=
  checked_range _ 16992 32 (by decide +kernel)
private theorem signRange17024 : Checked (pieceOK sweep) 17024 17056 :=
  checked_range _ 17024 32 (by decide +kernel)
private theorem signRange17056 : Checked (pieceOK sweep) 17056 17088 :=
  checked_range _ 17056 32 (by decide +kernel)
private theorem signRange17088 : Checked (pieceOK sweep) 17088 17120 :=
  checked_range _ 17088 32 (by decide +kernel)
private theorem signRange17120 : Checked (pieceOK sweep) 17120 17152 :=
  checked_range _ 17120 32 (by decide +kernel)
private theorem signRange17152 : Checked (pieceOK sweep) 17152 17184 :=
  checked_range _ 17152 32 (by decide +kernel)
private theorem signRange17184 : Checked (pieceOK sweep) 17184 17216 :=
  checked_range _ 17184 32 (by decide +kernel)
private theorem signRange17216 : Checked (pieceOK sweep) 17216 17248 :=
  checked_range _ 17216 32 (by decide +kernel)
private theorem signRange17248 : Checked (pieceOK sweep) 17248 17280 :=
  checked_range _ 17248 32 (by decide +kernel)
private theorem signRange17280 : Checked (pieceOK sweep) 17280 17312 :=
  checked_range _ 17280 32 (by decide +kernel)
private theorem signRange17312 : Checked (pieceOK sweep) 17312 17344 :=
  checked_range _ 17312 32 (by decide +kernel)
private theorem signRange17344 : Checked (pieceOK sweep) 17344 17376 :=
  checked_range _ 17344 32 (by decide +kernel)
private theorem signRange17376 : Checked (pieceOK sweep) 17376 17408 :=
  checked_range _ 17376 32 (by decide +kernel)
theorem signBlock16 : Checked (pieceOK sweep) 16384 17408 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange16384 signRange16416) (Sweep.Checked.join signRange16448 signRange16480)) (Sweep.Checked.join (Sweep.Checked.join signRange16512 signRange16544) (Sweep.Checked.join signRange16576 signRange16608))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange16640 signRange16672) (Sweep.Checked.join signRange16704 signRange16736)) (Sweep.Checked.join (Sweep.Checked.join signRange16768 signRange16800) (Sweep.Checked.join signRange16832 signRange16864)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange16896 signRange16928) (Sweep.Checked.join signRange16960 signRange16992)) (Sweep.Checked.join (Sweep.Checked.join signRange17024 signRange17056) (Sweep.Checked.join signRange17088 signRange17120))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange17152 signRange17184) (Sweep.Checked.join signRange17216 signRange17248)) (Sweep.Checked.join (Sweep.Checked.join signRange17280 signRange17312) (Sweep.Checked.join signRange17344 signRange17376)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
