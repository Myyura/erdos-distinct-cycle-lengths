module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange83968 : Checked (pieceOK sweep) 83968 84000 :=
  checked_range _ 83968 32 (by decide +kernel)
private theorem signRange84000 : Checked (pieceOK sweep) 84000 84032 :=
  checked_range _ 84000 32 (by decide +kernel)
private theorem signRange84032 : Checked (pieceOK sweep) 84032 84064 :=
  checked_range _ 84032 32 (by decide +kernel)
private theorem signRange84064 : Checked (pieceOK sweep) 84064 84096 :=
  checked_range _ 84064 32 (by decide +kernel)
private theorem signRange84096 : Checked (pieceOK sweep) 84096 84128 :=
  checked_range _ 84096 32 (by decide +kernel)
private theorem signRange84128 : Checked (pieceOK sweep) 84128 84160 :=
  checked_range _ 84128 32 (by decide +kernel)
private theorem signRange84160 : Checked (pieceOK sweep) 84160 84192 :=
  checked_range _ 84160 32 (by decide +kernel)
private theorem signRange84192 : Checked (pieceOK sweep) 84192 84224 :=
  checked_range _ 84192 32 (by decide +kernel)
private theorem signRange84224 : Checked (pieceOK sweep) 84224 84256 :=
  checked_range _ 84224 32 (by decide +kernel)
private theorem signRange84256 : Checked (pieceOK sweep) 84256 84288 :=
  checked_range _ 84256 32 (by decide +kernel)
private theorem signRange84288 : Checked (pieceOK sweep) 84288 84320 :=
  checked_range _ 84288 32 (by decide +kernel)
private theorem signRange84320 : Checked (pieceOK sweep) 84320 84352 :=
  checked_range _ 84320 32 (by decide +kernel)
private theorem signRange84352 : Checked (pieceOK sweep) 84352 84384 :=
  checked_range _ 84352 32 (by decide +kernel)
private theorem signRange84384 : Checked (pieceOK sweep) 84384 84416 :=
  checked_range _ 84384 32 (by decide +kernel)
private theorem signRange84416 : Checked (pieceOK sweep) 84416 84448 :=
  checked_range _ 84416 32 (by decide +kernel)
private theorem signRange84448 : Checked (pieceOK sweep) 84448 84480 :=
  checked_range _ 84448 32 (by decide +kernel)
private theorem signRange84480 : Checked (pieceOK sweep) 84480 84512 :=
  checked_range _ 84480 32 (by decide +kernel)
private theorem signRange84512 : Checked (pieceOK sweep) 84512 84544 :=
  checked_range _ 84512 32 (by decide +kernel)
private theorem signRange84544 : Checked (pieceOK sweep) 84544 84576 :=
  checked_range _ 84544 32 (by decide +kernel)
private theorem signRange84576 : Checked (pieceOK sweep) 84576 84608 :=
  checked_range _ 84576 32 (by decide +kernel)
private theorem signRange84608 : Checked (pieceOK sweep) 84608 84640 :=
  checked_range _ 84608 32 (by decide +kernel)
private theorem signRange84640 : Checked (pieceOK sweep) 84640 84672 :=
  checked_range _ 84640 32 (by decide +kernel)
private theorem signRange84672 : Checked (pieceOK sweep) 84672 84704 :=
  checked_range _ 84672 32 (by decide +kernel)
private theorem signRange84704 : Checked (pieceOK sweep) 84704 84736 :=
  checked_range _ 84704 32 (by decide +kernel)
private theorem signRange84736 : Checked (pieceOK sweep) 84736 84768 :=
  checked_range _ 84736 32 (by decide +kernel)
private theorem signRange84768 : Checked (pieceOK sweep) 84768 84800 :=
  checked_range _ 84768 32 (by decide +kernel)
private theorem signRange84800 : Checked (pieceOK sweep) 84800 84832 :=
  checked_range _ 84800 32 (by decide +kernel)
private theorem signRange84832 : Checked (pieceOK sweep) 84832 84864 :=
  checked_range _ 84832 32 (by decide +kernel)
private theorem signRange84864 : Checked (pieceOK sweep) 84864 84896 :=
  checked_range _ 84864 32 (by decide +kernel)
private theorem signRange84896 : Checked (pieceOK sweep) 84896 84928 :=
  checked_range _ 84896 32 (by decide +kernel)
private theorem signRange84928 : Checked (pieceOK sweep) 84928 84960 :=
  checked_range _ 84928 32 (by decide +kernel)
private theorem signRange84960 : Checked (pieceOK sweep) 84960 84992 :=
  checked_range _ 84960 32 (by decide +kernel)
theorem signBlock82 : Checked (pieceOK sweep) 83968 84992 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange83968 signRange84000) (Sweep.Checked.join signRange84032 signRange84064)) (Sweep.Checked.join (Sweep.Checked.join signRange84096 signRange84128) (Sweep.Checked.join signRange84160 signRange84192))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange84224 signRange84256) (Sweep.Checked.join signRange84288 signRange84320)) (Sweep.Checked.join (Sweep.Checked.join signRange84352 signRange84384) (Sweep.Checked.join signRange84416 signRange84448)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange84480 signRange84512) (Sweep.Checked.join signRange84544 signRange84576)) (Sweep.Checked.join (Sweep.Checked.join signRange84608 signRange84640) (Sweep.Checked.join signRange84672 signRange84704))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange84736 signRange84768) (Sweep.Checked.join signRange84800 signRange84832)) (Sweep.Checked.join (Sweep.Checked.join signRange84864 signRange84896) (Sweep.Checked.join signRange84928 signRange84960)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
