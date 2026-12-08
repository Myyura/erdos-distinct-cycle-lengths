module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange55296 : Checked (pieceOK sweep) 55296 55328 :=
  checked_range _ 55296 32 (by decide +kernel)
private theorem signRange55328 : Checked (pieceOK sweep) 55328 55360 :=
  checked_range _ 55328 32 (by decide +kernel)
private theorem signRange55360 : Checked (pieceOK sweep) 55360 55392 :=
  checked_range _ 55360 32 (by decide +kernel)
private theorem signRange55392 : Checked (pieceOK sweep) 55392 55424 :=
  checked_range _ 55392 32 (by decide +kernel)
private theorem signRange55424 : Checked (pieceOK sweep) 55424 55456 :=
  checked_range _ 55424 32 (by decide +kernel)
private theorem signRange55456 : Checked (pieceOK sweep) 55456 55488 :=
  checked_range _ 55456 32 (by decide +kernel)
private theorem signRange55488 : Checked (pieceOK sweep) 55488 55520 :=
  checked_range _ 55488 32 (by decide +kernel)
private theorem signRange55520 : Checked (pieceOK sweep) 55520 55552 :=
  checked_range _ 55520 32 (by decide +kernel)
private theorem signRange55552 : Checked (pieceOK sweep) 55552 55584 :=
  checked_range _ 55552 32 (by decide +kernel)
private theorem signRange55584 : Checked (pieceOK sweep) 55584 55616 :=
  checked_range _ 55584 32 (by decide +kernel)
private theorem signRange55616 : Checked (pieceOK sweep) 55616 55648 :=
  checked_range _ 55616 32 (by decide +kernel)
private theorem signRange55648 : Checked (pieceOK sweep) 55648 55680 :=
  checked_range _ 55648 32 (by decide +kernel)
private theorem signRange55680 : Checked (pieceOK sweep) 55680 55712 :=
  checked_range _ 55680 32 (by decide +kernel)
private theorem signRange55712 : Checked (pieceOK sweep) 55712 55744 :=
  checked_range _ 55712 32 (by decide +kernel)
private theorem signRange55744 : Checked (pieceOK sweep) 55744 55776 :=
  checked_range _ 55744 32 (by decide +kernel)
private theorem signRange55776 : Checked (pieceOK sweep) 55776 55808 :=
  checked_range _ 55776 32 (by decide +kernel)
private theorem signRange55808 : Checked (pieceOK sweep) 55808 55840 :=
  checked_range _ 55808 32 (by decide +kernel)
private theorem signRange55840 : Checked (pieceOK sweep) 55840 55872 :=
  checked_range _ 55840 32 (by decide +kernel)
private theorem signRange55872 : Checked (pieceOK sweep) 55872 55904 :=
  checked_range _ 55872 32 (by decide +kernel)
private theorem signRange55904 : Checked (pieceOK sweep) 55904 55936 :=
  checked_range _ 55904 32 (by decide +kernel)
private theorem signRange55936 : Checked (pieceOK sweep) 55936 55968 :=
  checked_range _ 55936 32 (by decide +kernel)
private theorem signRange55968 : Checked (pieceOK sweep) 55968 56000 :=
  checked_range _ 55968 32 (by decide +kernel)
private theorem signRange56000 : Checked (pieceOK sweep) 56000 56032 :=
  checked_range _ 56000 32 (by decide +kernel)
private theorem signRange56032 : Checked (pieceOK sweep) 56032 56064 :=
  checked_range _ 56032 32 (by decide +kernel)
private theorem signRange56064 : Checked (pieceOK sweep) 56064 56096 :=
  checked_range _ 56064 32 (by decide +kernel)
private theorem signRange56096 : Checked (pieceOK sweep) 56096 56128 :=
  checked_range _ 56096 32 (by decide +kernel)
private theorem signRange56128 : Checked (pieceOK sweep) 56128 56160 :=
  checked_range _ 56128 32 (by decide +kernel)
private theorem signRange56160 : Checked (pieceOK sweep) 56160 56192 :=
  checked_range _ 56160 32 (by decide +kernel)
private theorem signRange56192 : Checked (pieceOK sweep) 56192 56224 :=
  checked_range _ 56192 32 (by decide +kernel)
private theorem signRange56224 : Checked (pieceOK sweep) 56224 56256 :=
  checked_range _ 56224 32 (by decide +kernel)
private theorem signRange56256 : Checked (pieceOK sweep) 56256 56288 :=
  checked_range _ 56256 32 (by decide +kernel)
private theorem signRange56288 : Checked (pieceOK sweep) 56288 56320 :=
  checked_range _ 56288 32 (by decide +kernel)
theorem signBlock54 : Checked (pieceOK sweep) 55296 56320 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange55296 signRange55328) (Sweep.Checked.join signRange55360 signRange55392)) (Sweep.Checked.join (Sweep.Checked.join signRange55424 signRange55456) (Sweep.Checked.join signRange55488 signRange55520))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange55552 signRange55584) (Sweep.Checked.join signRange55616 signRange55648)) (Sweep.Checked.join (Sweep.Checked.join signRange55680 signRange55712) (Sweep.Checked.join signRange55744 signRange55776)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange55808 signRange55840) (Sweep.Checked.join signRange55872 signRange55904)) (Sweep.Checked.join (Sweep.Checked.join signRange55936 signRange55968) (Sweep.Checked.join signRange56000 signRange56032))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange56064 signRange56096) (Sweep.Checked.join signRange56128 signRange56160)) (Sweep.Checked.join (Sweep.Checked.join signRange56192 signRange56224) (Sweep.Checked.join signRange56256 signRange56288)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
