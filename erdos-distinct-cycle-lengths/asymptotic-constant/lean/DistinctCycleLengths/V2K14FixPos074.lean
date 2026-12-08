module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange75776 : Checked (pieceOK sweep) 75776 75808 :=
  checked_range _ 75776 32 (by decide +kernel)
private theorem signRange75808 : Checked (pieceOK sweep) 75808 75840 :=
  checked_range _ 75808 32 (by decide +kernel)
private theorem signRange75840 : Checked (pieceOK sweep) 75840 75872 :=
  checked_range _ 75840 32 (by decide +kernel)
private theorem signRange75872 : Checked (pieceOK sweep) 75872 75904 :=
  checked_range _ 75872 32 (by decide +kernel)
private theorem signRange75904 : Checked (pieceOK sweep) 75904 75936 :=
  checked_range _ 75904 32 (by decide +kernel)
private theorem signRange75936 : Checked (pieceOK sweep) 75936 75968 :=
  checked_range _ 75936 32 (by decide +kernel)
private theorem signRange75968 : Checked (pieceOK sweep) 75968 76000 :=
  checked_range _ 75968 32 (by decide +kernel)
private theorem signRange76000 : Checked (pieceOK sweep) 76000 76032 :=
  checked_range _ 76000 32 (by decide +kernel)
private theorem signRange76032 : Checked (pieceOK sweep) 76032 76064 :=
  checked_range _ 76032 32 (by decide +kernel)
private theorem signRange76064 : Checked (pieceOK sweep) 76064 76096 :=
  checked_range _ 76064 32 (by decide +kernel)
private theorem signRange76096 : Checked (pieceOK sweep) 76096 76128 :=
  checked_range _ 76096 32 (by decide +kernel)
private theorem signRange76128 : Checked (pieceOK sweep) 76128 76160 :=
  checked_range _ 76128 32 (by decide +kernel)
private theorem signRange76160 : Checked (pieceOK sweep) 76160 76192 :=
  checked_range _ 76160 32 (by decide +kernel)
private theorem signRange76192 : Checked (pieceOK sweep) 76192 76224 :=
  checked_range _ 76192 32 (by decide +kernel)
private theorem signRange76224 : Checked (pieceOK sweep) 76224 76256 :=
  checked_range _ 76224 32 (by decide +kernel)
private theorem signRange76256 : Checked (pieceOK sweep) 76256 76288 :=
  checked_range _ 76256 32 (by decide +kernel)
private theorem signRange76288 : Checked (pieceOK sweep) 76288 76320 :=
  checked_range _ 76288 32 (by decide +kernel)
private theorem signRange76320 : Checked (pieceOK sweep) 76320 76352 :=
  checked_range _ 76320 32 (by decide +kernel)
private theorem signRange76352 : Checked (pieceOK sweep) 76352 76384 :=
  checked_range _ 76352 32 (by decide +kernel)
private theorem signRange76384 : Checked (pieceOK sweep) 76384 76416 :=
  checked_range _ 76384 32 (by decide +kernel)
private theorem signRange76416 : Checked (pieceOK sweep) 76416 76448 :=
  checked_range _ 76416 32 (by decide +kernel)
private theorem signRange76448 : Checked (pieceOK sweep) 76448 76480 :=
  checked_range _ 76448 32 (by decide +kernel)
private theorem signRange76480 : Checked (pieceOK sweep) 76480 76512 :=
  checked_range _ 76480 32 (by decide +kernel)
private theorem signRange76512 : Checked (pieceOK sweep) 76512 76544 :=
  checked_range _ 76512 32 (by decide +kernel)
private theorem signRange76544 : Checked (pieceOK sweep) 76544 76576 :=
  checked_range _ 76544 32 (by decide +kernel)
private theorem signRange76576 : Checked (pieceOK sweep) 76576 76608 :=
  checked_range _ 76576 32 (by decide +kernel)
private theorem signRange76608 : Checked (pieceOK sweep) 76608 76640 :=
  checked_range _ 76608 32 (by decide +kernel)
private theorem signRange76640 : Checked (pieceOK sweep) 76640 76672 :=
  checked_range _ 76640 32 (by decide +kernel)
private theorem signRange76672 : Checked (pieceOK sweep) 76672 76704 :=
  checked_range _ 76672 32 (by decide +kernel)
private theorem signRange76704 : Checked (pieceOK sweep) 76704 76736 :=
  checked_range _ 76704 32 (by decide +kernel)
private theorem signRange76736 : Checked (pieceOK sweep) 76736 76768 :=
  checked_range _ 76736 32 (by decide +kernel)
private theorem signRange76768 : Checked (pieceOK sweep) 76768 76800 :=
  checked_range _ 76768 32 (by decide +kernel)
theorem signBlock74 : Checked (pieceOK sweep) 75776 76800 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange75776 signRange75808) (Sweep.Checked.join signRange75840 signRange75872)) (Sweep.Checked.join (Sweep.Checked.join signRange75904 signRange75936) (Sweep.Checked.join signRange75968 signRange76000))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange76032 signRange76064) (Sweep.Checked.join signRange76096 signRange76128)) (Sweep.Checked.join (Sweep.Checked.join signRange76160 signRange76192) (Sweep.Checked.join signRange76224 signRange76256)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange76288 signRange76320) (Sweep.Checked.join signRange76352 signRange76384)) (Sweep.Checked.join (Sweep.Checked.join signRange76416 signRange76448) (Sweep.Checked.join signRange76480 signRange76512))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange76544 signRange76576) (Sweep.Checked.join signRange76608 signRange76640)) (Sweep.Checked.join (Sweep.Checked.join signRange76672 signRange76704) (Sweep.Checked.join signRange76736 signRange76768)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
