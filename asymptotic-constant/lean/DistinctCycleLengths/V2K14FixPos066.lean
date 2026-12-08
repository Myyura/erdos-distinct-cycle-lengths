module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange67584 : Checked (pieceOK sweep) 67584 67616 :=
  checked_range _ 67584 32 (by decide +kernel)
private theorem signRange67616 : Checked (pieceOK sweep) 67616 67648 :=
  checked_range _ 67616 32 (by decide +kernel)
private theorem signRange67648 : Checked (pieceOK sweep) 67648 67680 :=
  checked_range _ 67648 32 (by decide +kernel)
private theorem signRange67680 : Checked (pieceOK sweep) 67680 67712 :=
  checked_range _ 67680 32 (by decide +kernel)
private theorem signRange67712 : Checked (pieceOK sweep) 67712 67744 :=
  checked_range _ 67712 32 (by decide +kernel)
private theorem signRange67744 : Checked (pieceOK sweep) 67744 67776 :=
  checked_range _ 67744 32 (by decide +kernel)
private theorem signRange67776 : Checked (pieceOK sweep) 67776 67808 :=
  checked_range _ 67776 32 (by decide +kernel)
private theorem signRange67808 : Checked (pieceOK sweep) 67808 67840 :=
  checked_range _ 67808 32 (by decide +kernel)
private theorem signRange67840 : Checked (pieceOK sweep) 67840 67872 :=
  checked_range _ 67840 32 (by decide +kernel)
private theorem signRange67872 : Checked (pieceOK sweep) 67872 67904 :=
  checked_range _ 67872 32 (by decide +kernel)
private theorem signRange67904 : Checked (pieceOK sweep) 67904 67936 :=
  checked_range _ 67904 32 (by decide +kernel)
private theorem signRange67936 : Checked (pieceOK sweep) 67936 67968 :=
  checked_range _ 67936 32 (by decide +kernel)
private theorem signRange67968 : Checked (pieceOK sweep) 67968 68000 :=
  checked_range _ 67968 32 (by decide +kernel)
private theorem signRange68000 : Checked (pieceOK sweep) 68000 68032 :=
  checked_range _ 68000 32 (by decide +kernel)
private theorem signRange68032 : Checked (pieceOK sweep) 68032 68064 :=
  checked_range _ 68032 32 (by decide +kernel)
private theorem signRange68064 : Checked (pieceOK sweep) 68064 68096 :=
  checked_range _ 68064 32 (by decide +kernel)
private theorem signRange68096 : Checked (pieceOK sweep) 68096 68128 :=
  checked_range _ 68096 32 (by decide +kernel)
private theorem signRange68128 : Checked (pieceOK sweep) 68128 68160 :=
  checked_range _ 68128 32 (by decide +kernel)
private theorem signRange68160 : Checked (pieceOK sweep) 68160 68192 :=
  checked_range _ 68160 32 (by decide +kernel)
private theorem signRange68192 : Checked (pieceOK sweep) 68192 68224 :=
  checked_range _ 68192 32 (by decide +kernel)
private theorem signRange68224 : Checked (pieceOK sweep) 68224 68256 :=
  checked_range _ 68224 32 (by decide +kernel)
private theorem signRange68256 : Checked (pieceOK sweep) 68256 68288 :=
  checked_range _ 68256 32 (by decide +kernel)
private theorem signRange68288 : Checked (pieceOK sweep) 68288 68320 :=
  checked_range _ 68288 32 (by decide +kernel)
private theorem signRange68320 : Checked (pieceOK sweep) 68320 68352 :=
  checked_range _ 68320 32 (by decide +kernel)
private theorem signRange68352 : Checked (pieceOK sweep) 68352 68384 :=
  checked_range _ 68352 32 (by decide +kernel)
private theorem signRange68384 : Checked (pieceOK sweep) 68384 68416 :=
  checked_range _ 68384 32 (by decide +kernel)
private theorem signRange68416 : Checked (pieceOK sweep) 68416 68448 :=
  checked_range _ 68416 32 (by decide +kernel)
private theorem signRange68448 : Checked (pieceOK sweep) 68448 68480 :=
  checked_range _ 68448 32 (by decide +kernel)
private theorem signRange68480 : Checked (pieceOK sweep) 68480 68512 :=
  checked_range _ 68480 32 (by decide +kernel)
private theorem signRange68512 : Checked (pieceOK sweep) 68512 68544 :=
  checked_range _ 68512 32 (by decide +kernel)
private theorem signRange68544 : Checked (pieceOK sweep) 68544 68576 :=
  checked_range _ 68544 32 (by decide +kernel)
private theorem signRange68576 : Checked (pieceOK sweep) 68576 68608 :=
  checked_range _ 68576 32 (by decide +kernel)
theorem signBlock66 : Checked (pieceOK sweep) 67584 68608 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange67584 signRange67616) (Sweep.Checked.join signRange67648 signRange67680)) (Sweep.Checked.join (Sweep.Checked.join signRange67712 signRange67744) (Sweep.Checked.join signRange67776 signRange67808))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange67840 signRange67872) (Sweep.Checked.join signRange67904 signRange67936)) (Sweep.Checked.join (Sweep.Checked.join signRange67968 signRange68000) (Sweep.Checked.join signRange68032 signRange68064)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange68096 signRange68128) (Sweep.Checked.join signRange68160 signRange68192)) (Sweep.Checked.join (Sweep.Checked.join signRange68224 signRange68256) (Sweep.Checked.join signRange68288 signRange68320))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange68352 signRange68384) (Sweep.Checked.join signRange68416 signRange68448)) (Sweep.Checked.join (Sweep.Checked.join signRange68480 signRange68512) (Sweep.Checked.join signRange68544 signRange68576)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
