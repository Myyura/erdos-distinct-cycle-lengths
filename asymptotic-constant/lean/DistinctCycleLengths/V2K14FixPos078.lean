module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange79872 : Checked (pieceOK sweep) 79872 79904 :=
  checked_range _ 79872 32 (by decide +kernel)
private theorem signRange79904 : Checked (pieceOK sweep) 79904 79936 :=
  checked_range _ 79904 32 (by decide +kernel)
private theorem signRange79936 : Checked (pieceOK sweep) 79936 79968 :=
  checked_range _ 79936 32 (by decide +kernel)
private theorem signRange79968 : Checked (pieceOK sweep) 79968 80000 :=
  checked_range _ 79968 32 (by decide +kernel)
private theorem signRange80000 : Checked (pieceOK sweep) 80000 80032 :=
  checked_range _ 80000 32 (by decide +kernel)
private theorem signRange80032 : Checked (pieceOK sweep) 80032 80064 :=
  checked_range _ 80032 32 (by decide +kernel)
private theorem signRange80064 : Checked (pieceOK sweep) 80064 80096 :=
  checked_range _ 80064 32 (by decide +kernel)
private theorem signRange80096 : Checked (pieceOK sweep) 80096 80128 :=
  checked_range _ 80096 32 (by decide +kernel)
private theorem signRange80128 : Checked (pieceOK sweep) 80128 80160 :=
  checked_range _ 80128 32 (by decide +kernel)
private theorem signRange80160 : Checked (pieceOK sweep) 80160 80192 :=
  checked_range _ 80160 32 (by decide +kernel)
private theorem signRange80192 : Checked (pieceOK sweep) 80192 80224 :=
  checked_range _ 80192 32 (by decide +kernel)
private theorem signRange80224 : Checked (pieceOK sweep) 80224 80256 :=
  checked_range _ 80224 32 (by decide +kernel)
private theorem signRange80256 : Checked (pieceOK sweep) 80256 80288 :=
  checked_range _ 80256 32 (by decide +kernel)
private theorem signRange80288 : Checked (pieceOK sweep) 80288 80320 :=
  checked_range _ 80288 32 (by decide +kernel)
private theorem signRange80320 : Checked (pieceOK sweep) 80320 80352 :=
  checked_range _ 80320 32 (by decide +kernel)
private theorem signRange80352 : Checked (pieceOK sweep) 80352 80384 :=
  checked_range _ 80352 32 (by decide +kernel)
private theorem signRange80384 : Checked (pieceOK sweep) 80384 80416 :=
  checked_range _ 80384 32 (by decide +kernel)
private theorem signRange80416 : Checked (pieceOK sweep) 80416 80448 :=
  checked_range _ 80416 32 (by decide +kernel)
private theorem signRange80448 : Checked (pieceOK sweep) 80448 80480 :=
  checked_range _ 80448 32 (by decide +kernel)
private theorem signRange80480 : Checked (pieceOK sweep) 80480 80512 :=
  checked_range _ 80480 32 (by decide +kernel)
private theorem signRange80512 : Checked (pieceOK sweep) 80512 80544 :=
  checked_range _ 80512 32 (by decide +kernel)
private theorem signRange80544 : Checked (pieceOK sweep) 80544 80576 :=
  checked_range _ 80544 32 (by decide +kernel)
private theorem signRange80576 : Checked (pieceOK sweep) 80576 80608 :=
  checked_range _ 80576 32 (by decide +kernel)
private theorem signRange80608 : Checked (pieceOK sweep) 80608 80640 :=
  checked_range _ 80608 32 (by decide +kernel)
private theorem signRange80640 : Checked (pieceOK sweep) 80640 80672 :=
  checked_range _ 80640 32 (by decide +kernel)
private theorem signRange80672 : Checked (pieceOK sweep) 80672 80704 :=
  checked_range _ 80672 32 (by decide +kernel)
private theorem signRange80704 : Checked (pieceOK sweep) 80704 80736 :=
  checked_range _ 80704 32 (by decide +kernel)
private theorem signRange80736 : Checked (pieceOK sweep) 80736 80768 :=
  checked_range _ 80736 32 (by decide +kernel)
private theorem signRange80768 : Checked (pieceOK sweep) 80768 80800 :=
  checked_range _ 80768 32 (by decide +kernel)
private theorem signRange80800 : Checked (pieceOK sweep) 80800 80832 :=
  checked_range _ 80800 32 (by decide +kernel)
private theorem signRange80832 : Checked (pieceOK sweep) 80832 80864 :=
  checked_range _ 80832 32 (by decide +kernel)
private theorem signRange80864 : Checked (pieceOK sweep) 80864 80896 :=
  checked_range _ 80864 32 (by decide +kernel)
theorem signBlock78 : Checked (pieceOK sweep) 79872 80896 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange79872 signRange79904) (Sweep.Checked.join signRange79936 signRange79968)) (Sweep.Checked.join (Sweep.Checked.join signRange80000 signRange80032) (Sweep.Checked.join signRange80064 signRange80096))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange80128 signRange80160) (Sweep.Checked.join signRange80192 signRange80224)) (Sweep.Checked.join (Sweep.Checked.join signRange80256 signRange80288) (Sweep.Checked.join signRange80320 signRange80352)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange80384 signRange80416) (Sweep.Checked.join signRange80448 signRange80480)) (Sweep.Checked.join (Sweep.Checked.join signRange80512 signRange80544) (Sweep.Checked.join signRange80576 signRange80608))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange80640 signRange80672) (Sweep.Checked.join signRange80704 signRange80736)) (Sweep.Checked.join (Sweep.Checked.join signRange80768 signRange80800) (Sweep.Checked.join signRange80832 signRange80864)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
