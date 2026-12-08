module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange68608 : Checked (pieceOK sweep) 68608 68640 :=
  checked_range _ 68608 32 (by decide +kernel)
private theorem signRange68640 : Checked (pieceOK sweep) 68640 68672 :=
  checked_range _ 68640 32 (by decide +kernel)
private theorem signRange68672 : Checked (pieceOK sweep) 68672 68704 :=
  checked_range _ 68672 32 (by decide +kernel)
private theorem signRange68704 : Checked (pieceOK sweep) 68704 68736 :=
  checked_range _ 68704 32 (by decide +kernel)
private theorem signRange68736 : Checked (pieceOK sweep) 68736 68768 :=
  checked_range _ 68736 32 (by decide +kernel)
private theorem signRange68768 : Checked (pieceOK sweep) 68768 68800 :=
  checked_range _ 68768 32 (by decide +kernel)
private theorem signRange68800 : Checked (pieceOK sweep) 68800 68832 :=
  checked_range _ 68800 32 (by decide +kernel)
private theorem signRange68832 : Checked (pieceOK sweep) 68832 68864 :=
  checked_range _ 68832 32 (by decide +kernel)
private theorem signRange68864 : Checked (pieceOK sweep) 68864 68896 :=
  checked_range _ 68864 32 (by decide +kernel)
private theorem signRange68896 : Checked (pieceOK sweep) 68896 68928 :=
  checked_range _ 68896 32 (by decide +kernel)
private theorem signRange68928 : Checked (pieceOK sweep) 68928 68960 :=
  checked_range _ 68928 32 (by decide +kernel)
private theorem signRange68960 : Checked (pieceOK sweep) 68960 68992 :=
  checked_range _ 68960 32 (by decide +kernel)
private theorem signRange68992 : Checked (pieceOK sweep) 68992 69024 :=
  checked_range _ 68992 32 (by decide +kernel)
private theorem signRange69024 : Checked (pieceOK sweep) 69024 69056 :=
  checked_range _ 69024 32 (by decide +kernel)
private theorem signRange69056 : Checked (pieceOK sweep) 69056 69088 :=
  checked_range _ 69056 32 (by decide +kernel)
private theorem signRange69088 : Checked (pieceOK sweep) 69088 69120 :=
  checked_range _ 69088 32 (by decide +kernel)
private theorem signRange69120 : Checked (pieceOK sweep) 69120 69152 :=
  checked_range _ 69120 32 (by decide +kernel)
private theorem signRange69152 : Checked (pieceOK sweep) 69152 69184 :=
  checked_range _ 69152 32 (by decide +kernel)
private theorem signRange69184 : Checked (pieceOK sweep) 69184 69216 :=
  checked_range _ 69184 32 (by decide +kernel)
private theorem signRange69216 : Checked (pieceOK sweep) 69216 69248 :=
  checked_range _ 69216 32 (by decide +kernel)
private theorem signRange69248 : Checked (pieceOK sweep) 69248 69280 :=
  checked_range _ 69248 32 (by decide +kernel)
private theorem signRange69280 : Checked (pieceOK sweep) 69280 69312 :=
  checked_range _ 69280 32 (by decide +kernel)
private theorem signRange69312 : Checked (pieceOK sweep) 69312 69344 :=
  checked_range _ 69312 32 (by decide +kernel)
private theorem signRange69344 : Checked (pieceOK sweep) 69344 69376 :=
  checked_range _ 69344 32 (by decide +kernel)
private theorem signRange69376 : Checked (pieceOK sweep) 69376 69408 :=
  checked_range _ 69376 32 (by decide +kernel)
private theorem signRange69408 : Checked (pieceOK sweep) 69408 69440 :=
  checked_range _ 69408 32 (by decide +kernel)
private theorem signRange69440 : Checked (pieceOK sweep) 69440 69472 :=
  checked_range _ 69440 32 (by decide +kernel)
private theorem signRange69472 : Checked (pieceOK sweep) 69472 69504 :=
  checked_range _ 69472 32 (by decide +kernel)
private theorem signRange69504 : Checked (pieceOK sweep) 69504 69536 :=
  checked_range _ 69504 32 (by decide +kernel)
private theorem signRange69536 : Checked (pieceOK sweep) 69536 69568 :=
  checked_range _ 69536 32 (by decide +kernel)
private theorem signRange69568 : Checked (pieceOK sweep) 69568 69600 :=
  checked_range _ 69568 32 (by decide +kernel)
private theorem signRange69600 : Checked (pieceOK sweep) 69600 69632 :=
  checked_range _ 69600 32 (by decide +kernel)
theorem signBlock67 : Checked (pieceOK sweep) 68608 69632 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange68608 signRange68640) (Sweep.Checked.join signRange68672 signRange68704)) (Sweep.Checked.join (Sweep.Checked.join signRange68736 signRange68768) (Sweep.Checked.join signRange68800 signRange68832))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange68864 signRange68896) (Sweep.Checked.join signRange68928 signRange68960)) (Sweep.Checked.join (Sweep.Checked.join signRange68992 signRange69024) (Sweep.Checked.join signRange69056 signRange69088)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange69120 signRange69152) (Sweep.Checked.join signRange69184 signRange69216)) (Sweep.Checked.join (Sweep.Checked.join signRange69248 signRange69280) (Sweep.Checked.join signRange69312 signRange69344))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange69376 signRange69408) (Sweep.Checked.join signRange69440 signRange69472)) (Sweep.Checked.join (Sweep.Checked.join signRange69504 signRange69536) (Sweep.Checked.join signRange69568 signRange69600)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
