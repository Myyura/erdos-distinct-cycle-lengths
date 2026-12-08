module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange23552 : Checked (pieceOK sweep) 23552 23584 :=
  checked_range _ 23552 32 (by decide +kernel)
private theorem signRange23584 : Checked (pieceOK sweep) 23584 23616 :=
  checked_range _ 23584 32 (by decide +kernel)
private theorem signRange23616 : Checked (pieceOK sweep) 23616 23648 :=
  checked_range _ 23616 32 (by decide +kernel)
private theorem signRange23648 : Checked (pieceOK sweep) 23648 23680 :=
  checked_range _ 23648 32 (by decide +kernel)
private theorem signRange23680 : Checked (pieceOK sweep) 23680 23712 :=
  checked_range _ 23680 32 (by decide +kernel)
private theorem signRange23712 : Checked (pieceOK sweep) 23712 23744 :=
  checked_range _ 23712 32 (by decide +kernel)
private theorem signRange23744 : Checked (pieceOK sweep) 23744 23776 :=
  checked_range _ 23744 32 (by decide +kernel)
private theorem signRange23776 : Checked (pieceOK sweep) 23776 23808 :=
  checked_range _ 23776 32 (by decide +kernel)
private theorem signRange23808 : Checked (pieceOK sweep) 23808 23840 :=
  checked_range _ 23808 32 (by decide +kernel)
private theorem signRange23840 : Checked (pieceOK sweep) 23840 23872 :=
  checked_range _ 23840 32 (by decide +kernel)
private theorem signRange23872 : Checked (pieceOK sweep) 23872 23904 :=
  checked_range _ 23872 32 (by decide +kernel)
private theorem signRange23904 : Checked (pieceOK sweep) 23904 23936 :=
  checked_range _ 23904 32 (by decide +kernel)
private theorem signRange23936 : Checked (pieceOK sweep) 23936 23968 :=
  checked_range _ 23936 32 (by decide +kernel)
private theorem signRange23968 : Checked (pieceOK sweep) 23968 24000 :=
  checked_range _ 23968 32 (by decide +kernel)
private theorem signRange24000 : Checked (pieceOK sweep) 24000 24032 :=
  checked_range _ 24000 32 (by decide +kernel)
private theorem signRange24032 : Checked (pieceOK sweep) 24032 24064 :=
  checked_range _ 24032 32 (by decide +kernel)
private theorem signRange24064 : Checked (pieceOK sweep) 24064 24096 :=
  checked_range _ 24064 32 (by decide +kernel)
private theorem signRange24096 : Checked (pieceOK sweep) 24096 24128 :=
  checked_range _ 24096 32 (by decide +kernel)
private theorem signRange24128 : Checked (pieceOK sweep) 24128 24160 :=
  checked_range _ 24128 32 (by decide +kernel)
private theorem signRange24160 : Checked (pieceOK sweep) 24160 24192 :=
  checked_range _ 24160 32 (by decide +kernel)
private theorem signRange24192 : Checked (pieceOK sweep) 24192 24224 :=
  checked_range _ 24192 32 (by decide +kernel)
private theorem signRange24224 : Checked (pieceOK sweep) 24224 24256 :=
  checked_range _ 24224 32 (by decide +kernel)
private theorem signRange24256 : Checked (pieceOK sweep) 24256 24288 :=
  checked_range _ 24256 32 (by decide +kernel)
private theorem signRange24288 : Checked (pieceOK sweep) 24288 24320 :=
  checked_range _ 24288 32 (by decide +kernel)
private theorem signRange24320 : Checked (pieceOK sweep) 24320 24352 :=
  checked_range _ 24320 32 (by decide +kernel)
private theorem signRange24352 : Checked (pieceOK sweep) 24352 24384 :=
  checked_range _ 24352 32 (by decide +kernel)
private theorem signRange24384 : Checked (pieceOK sweep) 24384 24416 :=
  checked_range _ 24384 32 (by decide +kernel)
private theorem signRange24416 : Checked (pieceOK sweep) 24416 24448 :=
  checked_range _ 24416 32 (by decide +kernel)
private theorem signRange24448 : Checked (pieceOK sweep) 24448 24480 :=
  checked_range _ 24448 32 (by decide +kernel)
private theorem signRange24480 : Checked (pieceOK sweep) 24480 24512 :=
  checked_range _ 24480 32 (by decide +kernel)
private theorem signRange24512 : Checked (pieceOK sweep) 24512 24544 :=
  checked_range _ 24512 32 (by decide +kernel)
private theorem signRange24544 : Checked (pieceOK sweep) 24544 24576 :=
  checked_range _ 24544 32 (by decide +kernel)
theorem signBlock23 : Checked (pieceOK sweep) 23552 24576 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange23552 signRange23584) (Sweep.Checked.join signRange23616 signRange23648)) (Sweep.Checked.join (Sweep.Checked.join signRange23680 signRange23712) (Sweep.Checked.join signRange23744 signRange23776))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange23808 signRange23840) (Sweep.Checked.join signRange23872 signRange23904)) (Sweep.Checked.join (Sweep.Checked.join signRange23936 signRange23968) (Sweep.Checked.join signRange24000 signRange24032)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange24064 signRange24096) (Sweep.Checked.join signRange24128 signRange24160)) (Sweep.Checked.join (Sweep.Checked.join signRange24192 signRange24224) (Sweep.Checked.join signRange24256 signRange24288))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange24320 signRange24352) (Sweep.Checked.join signRange24384 signRange24416)) (Sweep.Checked.join (Sweep.Checked.join signRange24448 signRange24480) (Sweep.Checked.join signRange24512 signRange24544)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
