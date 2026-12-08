module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange20480 : Checked (pieceOK sweep) 20480 20512 :=
  checked_range _ 20480 32 (by decide +kernel)
private theorem signRange20512 : Checked (pieceOK sweep) 20512 20544 :=
  checked_range _ 20512 32 (by decide +kernel)
private theorem signRange20544 : Checked (pieceOK sweep) 20544 20576 :=
  checked_range _ 20544 32 (by decide +kernel)
private theorem signRange20576 : Checked (pieceOK sweep) 20576 20608 :=
  checked_range _ 20576 32 (by decide +kernel)
private theorem signRange20608 : Checked (pieceOK sweep) 20608 20640 :=
  checked_range _ 20608 32 (by decide +kernel)
private theorem signRange20640 : Checked (pieceOK sweep) 20640 20672 :=
  checked_range _ 20640 32 (by decide +kernel)
private theorem signRange20672 : Checked (pieceOK sweep) 20672 20704 :=
  checked_range _ 20672 32 (by decide +kernel)
private theorem signRange20704 : Checked (pieceOK sweep) 20704 20736 :=
  checked_range _ 20704 32 (by decide +kernel)
private theorem signRange20736 : Checked (pieceOK sweep) 20736 20768 :=
  checked_range _ 20736 32 (by decide +kernel)
private theorem signRange20768 : Checked (pieceOK sweep) 20768 20800 :=
  checked_range _ 20768 32 (by decide +kernel)
private theorem signRange20800 : Checked (pieceOK sweep) 20800 20832 :=
  checked_range _ 20800 32 (by decide +kernel)
private theorem signRange20832 : Checked (pieceOK sweep) 20832 20864 :=
  checked_range _ 20832 32 (by decide +kernel)
private theorem signRange20864 : Checked (pieceOK sweep) 20864 20896 :=
  checked_range _ 20864 32 (by decide +kernel)
private theorem signRange20896 : Checked (pieceOK sweep) 20896 20928 :=
  checked_range _ 20896 32 (by decide +kernel)
private theorem signRange20928 : Checked (pieceOK sweep) 20928 20960 :=
  checked_range _ 20928 32 (by decide +kernel)
private theorem signRange20960 : Checked (pieceOK sweep) 20960 20992 :=
  checked_range _ 20960 32 (by decide +kernel)
private theorem signRange20992 : Checked (pieceOK sweep) 20992 21024 :=
  checked_range _ 20992 32 (by decide +kernel)
private theorem signRange21024 : Checked (pieceOK sweep) 21024 21056 :=
  checked_range _ 21024 32 (by decide +kernel)
private theorem signRange21056 : Checked (pieceOK sweep) 21056 21088 :=
  checked_range _ 21056 32 (by decide +kernel)
private theorem signRange21088 : Checked (pieceOK sweep) 21088 21120 :=
  checked_range _ 21088 32 (by decide +kernel)
private theorem signRange21120 : Checked (pieceOK sweep) 21120 21152 :=
  checked_range _ 21120 32 (by decide +kernel)
private theorem signRange21152 : Checked (pieceOK sweep) 21152 21184 :=
  checked_range _ 21152 32 (by decide +kernel)
private theorem signRange21184 : Checked (pieceOK sweep) 21184 21216 :=
  checked_range _ 21184 32 (by decide +kernel)
private theorem signRange21216 : Checked (pieceOK sweep) 21216 21248 :=
  checked_range _ 21216 32 (by decide +kernel)
private theorem signRange21248 : Checked (pieceOK sweep) 21248 21280 :=
  checked_range _ 21248 32 (by decide +kernel)
private theorem signRange21280 : Checked (pieceOK sweep) 21280 21312 :=
  checked_range _ 21280 32 (by decide +kernel)
private theorem signRange21312 : Checked (pieceOK sweep) 21312 21344 :=
  checked_range _ 21312 32 (by decide +kernel)
private theorem signRange21344 : Checked (pieceOK sweep) 21344 21376 :=
  checked_range _ 21344 32 (by decide +kernel)
private theorem signRange21376 : Checked (pieceOK sweep) 21376 21408 :=
  checked_range _ 21376 32 (by decide +kernel)
private theorem signRange21408 : Checked (pieceOK sweep) 21408 21440 :=
  checked_range _ 21408 32 (by decide +kernel)
private theorem signRange21440 : Checked (pieceOK sweep) 21440 21472 :=
  checked_range _ 21440 32 (by decide +kernel)
private theorem signRange21472 : Checked (pieceOK sweep) 21472 21504 :=
  checked_range _ 21472 32 (by decide +kernel)
theorem signBlock20 : Checked (pieceOK sweep) 20480 21504 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange20480 signRange20512) (Sweep.Checked.join signRange20544 signRange20576)) (Sweep.Checked.join (Sweep.Checked.join signRange20608 signRange20640) (Sweep.Checked.join signRange20672 signRange20704))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange20736 signRange20768) (Sweep.Checked.join signRange20800 signRange20832)) (Sweep.Checked.join (Sweep.Checked.join signRange20864 signRange20896) (Sweep.Checked.join signRange20928 signRange20960)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange20992 signRange21024) (Sweep.Checked.join signRange21056 signRange21088)) (Sweep.Checked.join (Sweep.Checked.join signRange21120 signRange21152) (Sweep.Checked.join signRange21184 signRange21216))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange21248 signRange21280) (Sweep.Checked.join signRange21312 signRange21344)) (Sweep.Checked.join (Sweep.Checked.join signRange21376 signRange21408) (Sweep.Checked.join signRange21440 signRange21472)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
