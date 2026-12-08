module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange48128 : Checked (pieceOK sweep) 48128 48160 :=
  checked_range _ 48128 32 (by decide +kernel)
private theorem signRange48160 : Checked (pieceOK sweep) 48160 48192 :=
  checked_range _ 48160 32 (by decide +kernel)
private theorem signRange48192 : Checked (pieceOK sweep) 48192 48224 :=
  checked_range _ 48192 32 (by decide +kernel)
private theorem signRange48224 : Checked (pieceOK sweep) 48224 48256 :=
  checked_range _ 48224 32 (by decide +kernel)
private theorem signRange48256 : Checked (pieceOK sweep) 48256 48288 :=
  checked_range _ 48256 32 (by decide +kernel)
private theorem signRange48288 : Checked (pieceOK sweep) 48288 48320 :=
  checked_range _ 48288 32 (by decide +kernel)
private theorem signRange48320 : Checked (pieceOK sweep) 48320 48352 :=
  checked_range _ 48320 32 (by decide +kernel)
private theorem signRange48352 : Checked (pieceOK sweep) 48352 48384 :=
  checked_range _ 48352 32 (by decide +kernel)
private theorem signRange48384 : Checked (pieceOK sweep) 48384 48416 :=
  checked_range _ 48384 32 (by decide +kernel)
private theorem signRange48416 : Checked (pieceOK sweep) 48416 48448 :=
  checked_range _ 48416 32 (by decide +kernel)
private theorem signRange48448 : Checked (pieceOK sweep) 48448 48480 :=
  checked_range _ 48448 32 (by decide +kernel)
private theorem signRange48480 : Checked (pieceOK sweep) 48480 48512 :=
  checked_range _ 48480 32 (by decide +kernel)
private theorem signRange48512 : Checked (pieceOK sweep) 48512 48544 :=
  checked_range _ 48512 32 (by decide +kernel)
private theorem signRange48544 : Checked (pieceOK sweep) 48544 48576 :=
  checked_range _ 48544 32 (by decide +kernel)
private theorem signRange48576 : Checked (pieceOK sweep) 48576 48608 :=
  checked_range _ 48576 32 (by decide +kernel)
private theorem signRange48608 : Checked (pieceOK sweep) 48608 48640 :=
  checked_range _ 48608 32 (by decide +kernel)
private theorem signRange48640 : Checked (pieceOK sweep) 48640 48672 :=
  checked_range _ 48640 32 (by decide +kernel)
private theorem signRange48672 : Checked (pieceOK sweep) 48672 48704 :=
  checked_range _ 48672 32 (by decide +kernel)
private theorem signRange48704 : Checked (pieceOK sweep) 48704 48736 :=
  checked_range _ 48704 32 (by decide +kernel)
private theorem signRange48736 : Checked (pieceOK sweep) 48736 48768 :=
  checked_range _ 48736 32 (by decide +kernel)
private theorem signRange48768 : Checked (pieceOK sweep) 48768 48800 :=
  checked_range _ 48768 32 (by decide +kernel)
private theorem signRange48800 : Checked (pieceOK sweep) 48800 48832 :=
  checked_range _ 48800 32 (by decide +kernel)
private theorem signRange48832 : Checked (pieceOK sweep) 48832 48864 :=
  checked_range _ 48832 32 (by decide +kernel)
private theorem signRange48864 : Checked (pieceOK sweep) 48864 48896 :=
  checked_range _ 48864 32 (by decide +kernel)
private theorem signRange48896 : Checked (pieceOK sweep) 48896 48928 :=
  checked_range _ 48896 32 (by decide +kernel)
private theorem signRange48928 : Checked (pieceOK sweep) 48928 48960 :=
  checked_range _ 48928 32 (by decide +kernel)
private theorem signRange48960 : Checked (pieceOK sweep) 48960 48992 :=
  checked_range _ 48960 32 (by decide +kernel)
private theorem signRange48992 : Checked (pieceOK sweep) 48992 49024 :=
  checked_range _ 48992 32 (by decide +kernel)
private theorem signRange49024 : Checked (pieceOK sweep) 49024 49056 :=
  checked_range _ 49024 32 (by decide +kernel)
private theorem signRange49056 : Checked (pieceOK sweep) 49056 49088 :=
  checked_range _ 49056 32 (by decide +kernel)
private theorem signRange49088 : Checked (pieceOK sweep) 49088 49120 :=
  checked_range _ 49088 32 (by decide +kernel)
private theorem signRange49120 : Checked (pieceOK sweep) 49120 49152 :=
  checked_range _ 49120 32 (by decide +kernel)
theorem signBlock47 : Checked (pieceOK sweep) 48128 49152 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange48128 signRange48160) (Sweep.Checked.join signRange48192 signRange48224)) (Sweep.Checked.join (Sweep.Checked.join signRange48256 signRange48288) (Sweep.Checked.join signRange48320 signRange48352))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange48384 signRange48416) (Sweep.Checked.join signRange48448 signRange48480)) (Sweep.Checked.join (Sweep.Checked.join signRange48512 signRange48544) (Sweep.Checked.join signRange48576 signRange48608)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange48640 signRange48672) (Sweep.Checked.join signRange48704 signRange48736)) (Sweep.Checked.join (Sweep.Checked.join signRange48768 signRange48800) (Sweep.Checked.join signRange48832 signRange48864))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange48896 signRange48928) (Sweep.Checked.join signRange48960 signRange48992)) (Sweep.Checked.join (Sweep.Checked.join signRange49024 signRange49056) (Sweep.Checked.join signRange49088 signRange49120)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
