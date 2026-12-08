module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange8192 : Checked (pieceOK sweep) 8192 8224 :=
  checked_range _ 8192 32 (by decide +kernel)
private theorem signRange8224 : Checked (pieceOK sweep) 8224 8256 :=
  checked_range _ 8224 32 (by decide +kernel)
private theorem signRange8256 : Checked (pieceOK sweep) 8256 8288 :=
  checked_range _ 8256 32 (by decide +kernel)
private theorem signRange8288 : Checked (pieceOK sweep) 8288 8320 :=
  checked_range _ 8288 32 (by decide +kernel)
private theorem signRange8320 : Checked (pieceOK sweep) 8320 8352 :=
  checked_range _ 8320 32 (by decide +kernel)
private theorem signRange8352 : Checked (pieceOK sweep) 8352 8384 :=
  checked_range _ 8352 32 (by decide +kernel)
private theorem signRange8384 : Checked (pieceOK sweep) 8384 8416 :=
  checked_range _ 8384 32 (by decide +kernel)
private theorem signRange8416 : Checked (pieceOK sweep) 8416 8448 :=
  checked_range _ 8416 32 (by decide +kernel)
private theorem signRange8448 : Checked (pieceOK sweep) 8448 8480 :=
  checked_range _ 8448 32 (by decide +kernel)
private theorem signRange8480 : Checked (pieceOK sweep) 8480 8512 :=
  checked_range _ 8480 32 (by decide +kernel)
private theorem signRange8512 : Checked (pieceOK sweep) 8512 8544 :=
  checked_range _ 8512 32 (by decide +kernel)
private theorem signRange8544 : Checked (pieceOK sweep) 8544 8576 :=
  checked_range _ 8544 32 (by decide +kernel)
private theorem signRange8576 : Checked (pieceOK sweep) 8576 8608 :=
  checked_range _ 8576 32 (by decide +kernel)
private theorem signRange8608 : Checked (pieceOK sweep) 8608 8640 :=
  checked_range _ 8608 32 (by decide +kernel)
private theorem signRange8640 : Checked (pieceOK sweep) 8640 8672 :=
  checked_range _ 8640 32 (by decide +kernel)
private theorem signRange8672 : Checked (pieceOK sweep) 8672 8704 :=
  checked_range _ 8672 32 (by decide +kernel)
private theorem signRange8704 : Checked (pieceOK sweep) 8704 8736 :=
  checked_range _ 8704 32 (by decide +kernel)
private theorem signRange8736 : Checked (pieceOK sweep) 8736 8768 :=
  checked_range _ 8736 32 (by decide +kernel)
private theorem signRange8768 : Checked (pieceOK sweep) 8768 8800 :=
  checked_range _ 8768 32 (by decide +kernel)
private theorem signRange8800 : Checked (pieceOK sweep) 8800 8832 :=
  checked_range _ 8800 32 (by decide +kernel)
private theorem signRange8832 : Checked (pieceOK sweep) 8832 8864 :=
  checked_range _ 8832 32 (by decide +kernel)
private theorem signRange8864 : Checked (pieceOK sweep) 8864 8896 :=
  checked_range _ 8864 32 (by decide +kernel)
private theorem signRange8896 : Checked (pieceOK sweep) 8896 8928 :=
  checked_range _ 8896 32 (by decide +kernel)
private theorem signRange8928 : Checked (pieceOK sweep) 8928 8960 :=
  checked_range _ 8928 32 (by decide +kernel)
private theorem signRange8960 : Checked (pieceOK sweep) 8960 8992 :=
  checked_range _ 8960 32 (by decide +kernel)
private theorem signRange8992 : Checked (pieceOK sweep) 8992 9024 :=
  checked_range _ 8992 32 (by decide +kernel)
private theorem signRange9024 : Checked (pieceOK sweep) 9024 9056 :=
  checked_range _ 9024 32 (by decide +kernel)
private theorem signRange9056 : Checked (pieceOK sweep) 9056 9088 :=
  checked_range _ 9056 32 (by decide +kernel)
private theorem signRange9088 : Checked (pieceOK sweep) 9088 9120 :=
  checked_range _ 9088 32 (by decide +kernel)
private theorem signRange9120 : Checked (pieceOK sweep) 9120 9152 :=
  checked_range _ 9120 32 (by decide +kernel)
private theorem signRange9152 : Checked (pieceOK sweep) 9152 9184 :=
  checked_range _ 9152 32 (by decide +kernel)
private theorem signRange9184 : Checked (pieceOK sweep) 9184 9216 :=
  checked_range _ 9184 32 (by decide +kernel)
theorem signBlock8 : Checked (pieceOK sweep) 8192 9216 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange8192 signRange8224) (Sweep.Checked.join signRange8256 signRange8288)) (Sweep.Checked.join (Sweep.Checked.join signRange8320 signRange8352) (Sweep.Checked.join signRange8384 signRange8416))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange8448 signRange8480) (Sweep.Checked.join signRange8512 signRange8544)) (Sweep.Checked.join (Sweep.Checked.join signRange8576 signRange8608) (Sweep.Checked.join signRange8640 signRange8672)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange8704 signRange8736) (Sweep.Checked.join signRange8768 signRange8800)) (Sweep.Checked.join (Sweep.Checked.join signRange8832 signRange8864) (Sweep.Checked.join signRange8896 signRange8928))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange8960 signRange8992) (Sweep.Checked.join signRange9024 signRange9056)) (Sweep.Checked.join (Sweep.Checked.join signRange9088 signRange9120) (Sweep.Checked.join signRange9152 signRange9184)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
