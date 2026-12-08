module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange64512 : Checked (pieceOK sweep) 64512 64544 :=
  checked_range _ 64512 32 (by decide +kernel)
private theorem signRange64544 : Checked (pieceOK sweep) 64544 64576 :=
  checked_range _ 64544 32 (by decide +kernel)
private theorem signRange64576 : Checked (pieceOK sweep) 64576 64608 :=
  checked_range _ 64576 32 (by decide +kernel)
private theorem signRange64608 : Checked (pieceOK sweep) 64608 64640 :=
  checked_range _ 64608 32 (by decide +kernel)
private theorem signRange64640 : Checked (pieceOK sweep) 64640 64672 :=
  checked_range _ 64640 32 (by decide +kernel)
private theorem signRange64672 : Checked (pieceOK sweep) 64672 64704 :=
  checked_range _ 64672 32 (by decide +kernel)
private theorem signRange64704 : Checked (pieceOK sweep) 64704 64736 :=
  checked_range _ 64704 32 (by decide +kernel)
private theorem signRange64736 : Checked (pieceOK sweep) 64736 64768 :=
  checked_range _ 64736 32 (by decide +kernel)
private theorem signRange64768 : Checked (pieceOK sweep) 64768 64800 :=
  checked_range _ 64768 32 (by decide +kernel)
private theorem signRange64800 : Checked (pieceOK sweep) 64800 64832 :=
  checked_range _ 64800 32 (by decide +kernel)
private theorem signRange64832 : Checked (pieceOK sweep) 64832 64864 :=
  checked_range _ 64832 32 (by decide +kernel)
private theorem signRange64864 : Checked (pieceOK sweep) 64864 64896 :=
  checked_range _ 64864 32 (by decide +kernel)
private theorem signRange64896 : Checked (pieceOK sweep) 64896 64928 :=
  checked_range _ 64896 32 (by decide +kernel)
private theorem signRange64928 : Checked (pieceOK sweep) 64928 64960 :=
  checked_range _ 64928 32 (by decide +kernel)
private theorem signRange64960 : Checked (pieceOK sweep) 64960 64992 :=
  checked_range _ 64960 32 (by decide +kernel)
private theorem signRange64992 : Checked (pieceOK sweep) 64992 65024 :=
  checked_range _ 64992 32 (by decide +kernel)
private theorem signRange65024 : Checked (pieceOK sweep) 65024 65056 :=
  checked_range _ 65024 32 (by decide +kernel)
private theorem signRange65056 : Checked (pieceOK sweep) 65056 65088 :=
  checked_range _ 65056 32 (by decide +kernel)
private theorem signRange65088 : Checked (pieceOK sweep) 65088 65120 :=
  checked_range _ 65088 32 (by decide +kernel)
private theorem signRange65120 : Checked (pieceOK sweep) 65120 65152 :=
  checked_range _ 65120 32 (by decide +kernel)
private theorem signRange65152 : Checked (pieceOK sweep) 65152 65184 :=
  checked_range _ 65152 32 (by decide +kernel)
private theorem signRange65184 : Checked (pieceOK sweep) 65184 65216 :=
  checked_range _ 65184 32 (by decide +kernel)
private theorem signRange65216 : Checked (pieceOK sweep) 65216 65248 :=
  checked_range _ 65216 32 (by decide +kernel)
private theorem signRange65248 : Checked (pieceOK sweep) 65248 65280 :=
  checked_range _ 65248 32 (by decide +kernel)
private theorem signRange65280 : Checked (pieceOK sweep) 65280 65312 :=
  checked_range _ 65280 32 (by decide +kernel)
private theorem signRange65312 : Checked (pieceOK sweep) 65312 65344 :=
  checked_range _ 65312 32 (by decide +kernel)
private theorem signRange65344 : Checked (pieceOK sweep) 65344 65376 :=
  checked_range _ 65344 32 (by decide +kernel)
private theorem signRange65376 : Checked (pieceOK sweep) 65376 65408 :=
  checked_range _ 65376 32 (by decide +kernel)
private theorem signRange65408 : Checked (pieceOK sweep) 65408 65440 :=
  checked_range _ 65408 32 (by decide +kernel)
private theorem signRange65440 : Checked (pieceOK sweep) 65440 65472 :=
  checked_range _ 65440 32 (by decide +kernel)
private theorem signRange65472 : Checked (pieceOK sweep) 65472 65504 :=
  checked_range _ 65472 32 (by decide +kernel)
private theorem signRange65504 : Checked (pieceOK sweep) 65504 65536 :=
  checked_range _ 65504 32 (by decide +kernel)
theorem signBlock63 : Checked (pieceOK sweep) 64512 65536 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange64512 signRange64544) (Sweep.Checked.join signRange64576 signRange64608)) (Sweep.Checked.join (Sweep.Checked.join signRange64640 signRange64672) (Sweep.Checked.join signRange64704 signRange64736))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange64768 signRange64800) (Sweep.Checked.join signRange64832 signRange64864)) (Sweep.Checked.join (Sweep.Checked.join signRange64896 signRange64928) (Sweep.Checked.join signRange64960 signRange64992)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange65024 signRange65056) (Sweep.Checked.join signRange65088 signRange65120)) (Sweep.Checked.join (Sweep.Checked.join signRange65152 signRange65184) (Sweep.Checked.join signRange65216 signRange65248))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange65280 signRange65312) (Sweep.Checked.join signRange65344 signRange65376)) (Sweep.Checked.join (Sweep.Checked.join signRange65408 signRange65440) (Sweep.Checked.join signRange65472 signRange65504)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
