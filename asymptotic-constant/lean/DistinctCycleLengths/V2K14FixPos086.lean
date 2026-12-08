module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange88064 : Checked (pieceOK sweep) 88064 88096 :=
  checked_range _ 88064 32 (by decide +kernel)
private theorem signRange88096 : Checked (pieceOK sweep) 88096 88128 :=
  checked_range _ 88096 32 (by decide +kernel)
private theorem signRange88128 : Checked (pieceOK sweep) 88128 88160 :=
  checked_range _ 88128 32 (by decide +kernel)
private theorem signRange88160 : Checked (pieceOK sweep) 88160 88192 :=
  checked_range _ 88160 32 (by decide +kernel)
private theorem signRange88192 : Checked (pieceOK sweep) 88192 88224 :=
  checked_range _ 88192 32 (by decide +kernel)
private theorem signRange88224 : Checked (pieceOK sweep) 88224 88256 :=
  checked_range _ 88224 32 (by decide +kernel)
private theorem signRange88256 : Checked (pieceOK sweep) 88256 88288 :=
  checked_range _ 88256 32 (by decide +kernel)
private theorem signRange88288 : Checked (pieceOK sweep) 88288 88320 :=
  checked_range _ 88288 32 (by decide +kernel)
private theorem signRange88320 : Checked (pieceOK sweep) 88320 88352 :=
  checked_range _ 88320 32 (by decide +kernel)
private theorem signRange88352 : Checked (pieceOK sweep) 88352 88384 :=
  checked_range _ 88352 32 (by decide +kernel)
private theorem signRange88384 : Checked (pieceOK sweep) 88384 88416 :=
  checked_range _ 88384 32 (by decide +kernel)
private theorem signRange88416 : Checked (pieceOK sweep) 88416 88448 :=
  checked_range _ 88416 32 (by decide +kernel)
private theorem signRange88448 : Checked (pieceOK sweep) 88448 88480 :=
  checked_range _ 88448 32 (by decide +kernel)
private theorem signRange88480 : Checked (pieceOK sweep) 88480 88512 :=
  checked_range _ 88480 32 (by decide +kernel)
private theorem signRange88512 : Checked (pieceOK sweep) 88512 88544 :=
  checked_range _ 88512 32 (by decide +kernel)
private theorem signRange88544 : Checked (pieceOK sweep) 88544 88576 :=
  checked_range _ 88544 32 (by decide +kernel)
private theorem signRange88576 : Checked (pieceOK sweep) 88576 88608 :=
  checked_range _ 88576 32 (by decide +kernel)
private theorem signRange88608 : Checked (pieceOK sweep) 88608 88640 :=
  checked_range _ 88608 32 (by decide +kernel)
private theorem signRange88640 : Checked (pieceOK sweep) 88640 88672 :=
  checked_range _ 88640 32 (by decide +kernel)
private theorem signRange88672 : Checked (pieceOK sweep) 88672 88704 :=
  checked_range _ 88672 32 (by decide +kernel)
private theorem signRange88704 : Checked (pieceOK sweep) 88704 88736 :=
  checked_range _ 88704 32 (by decide +kernel)
private theorem signRange88736 : Checked (pieceOK sweep) 88736 88768 :=
  checked_range _ 88736 32 (by decide +kernel)
private theorem signRange88768 : Checked (pieceOK sweep) 88768 88800 :=
  checked_range _ 88768 32 (by decide +kernel)
private theorem signRange88800 : Checked (pieceOK sweep) 88800 88832 :=
  checked_range _ 88800 32 (by decide +kernel)
private theorem signRange88832 : Checked (pieceOK sweep) 88832 88864 :=
  checked_range _ 88832 32 (by decide +kernel)
private theorem signRange88864 : Checked (pieceOK sweep) 88864 88896 :=
  checked_range _ 88864 32 (by decide +kernel)
private theorem signRange88896 : Checked (pieceOK sweep) 88896 88928 :=
  checked_range _ 88896 32 (by decide +kernel)
private theorem signRange88928 : Checked (pieceOK sweep) 88928 88960 :=
  checked_range _ 88928 32 (by decide +kernel)
private theorem signRange88960 : Checked (pieceOK sweep) 88960 88992 :=
  checked_range _ 88960 32 (by decide +kernel)
private theorem signRange88992 : Checked (pieceOK sweep) 88992 89024 :=
  checked_range _ 88992 32 (by decide +kernel)
private theorem signRange89024 : Checked (pieceOK sweep) 89024 89056 :=
  checked_range _ 89024 32 (by decide +kernel)
private theorem signRange89056 : Checked (pieceOK sweep) 89056 89088 :=
  checked_range _ 89056 32 (by decide +kernel)
theorem signBlock86 : Checked (pieceOK sweep) 88064 89088 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange88064 signRange88096) (Sweep.Checked.join signRange88128 signRange88160)) (Sweep.Checked.join (Sweep.Checked.join signRange88192 signRange88224) (Sweep.Checked.join signRange88256 signRange88288))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange88320 signRange88352) (Sweep.Checked.join signRange88384 signRange88416)) (Sweep.Checked.join (Sweep.Checked.join signRange88448 signRange88480) (Sweep.Checked.join signRange88512 signRange88544)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange88576 signRange88608) (Sweep.Checked.join signRange88640 signRange88672)) (Sweep.Checked.join (Sweep.Checked.join signRange88704 signRange88736) (Sweep.Checked.join signRange88768 signRange88800))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange88832 signRange88864) (Sweep.Checked.join signRange88896 signRange88928)) (Sweep.Checked.join (Sweep.Checked.join signRange88960 signRange88992) (Sweep.Checked.join signRange89024 signRange89056)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
