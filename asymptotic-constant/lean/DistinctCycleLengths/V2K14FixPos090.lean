module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange92160 : Checked (pieceOK sweep) 92160 92192 :=
  checked_range _ 92160 32 (by decide +kernel)
private theorem signRange92192 : Checked (pieceOK sweep) 92192 92224 :=
  checked_range _ 92192 32 (by decide +kernel)
private theorem signRange92224 : Checked (pieceOK sweep) 92224 92256 :=
  checked_range _ 92224 32 (by decide +kernel)
private theorem signRange92256 : Checked (pieceOK sweep) 92256 92288 :=
  checked_range _ 92256 32 (by decide +kernel)
private theorem signRange92288 : Checked (pieceOK sweep) 92288 92320 :=
  checked_range _ 92288 32 (by decide +kernel)
private theorem signRange92320 : Checked (pieceOK sweep) 92320 92352 :=
  checked_range _ 92320 32 (by decide +kernel)
private theorem signRange92352 : Checked (pieceOK sweep) 92352 92384 :=
  checked_range _ 92352 32 (by decide +kernel)
private theorem signRange92384 : Checked (pieceOK sweep) 92384 92416 :=
  checked_range _ 92384 32 (by decide +kernel)
private theorem signRange92416 : Checked (pieceOK sweep) 92416 92448 :=
  checked_range _ 92416 32 (by decide +kernel)
private theorem signRange92448 : Checked (pieceOK sweep) 92448 92480 :=
  checked_range _ 92448 32 (by decide +kernel)
private theorem signRange92480 : Checked (pieceOK sweep) 92480 92512 :=
  checked_range _ 92480 32 (by decide +kernel)
private theorem signRange92512 : Checked (pieceOK sweep) 92512 92544 :=
  checked_range _ 92512 32 (by decide +kernel)
private theorem signRange92544 : Checked (pieceOK sweep) 92544 92576 :=
  checked_range _ 92544 32 (by decide +kernel)
private theorem signRange92576 : Checked (pieceOK sweep) 92576 92608 :=
  checked_range _ 92576 32 (by decide +kernel)
private theorem signRange92608 : Checked (pieceOK sweep) 92608 92640 :=
  checked_range _ 92608 32 (by decide +kernel)
private theorem signRange92640 : Checked (pieceOK sweep) 92640 92672 :=
  checked_range _ 92640 32 (by decide +kernel)
private theorem signRange92672 : Checked (pieceOK sweep) 92672 92704 :=
  checked_range _ 92672 32 (by decide +kernel)
private theorem signRange92704 : Checked (pieceOK sweep) 92704 92736 :=
  checked_range _ 92704 32 (by decide +kernel)
private theorem signRange92736 : Checked (pieceOK sweep) 92736 92768 :=
  checked_range _ 92736 32 (by decide +kernel)
private theorem signRange92768 : Checked (pieceOK sweep) 92768 92800 :=
  checked_range _ 92768 32 (by decide +kernel)
private theorem signRange92800 : Checked (pieceOK sweep) 92800 92832 :=
  checked_range _ 92800 32 (by decide +kernel)
private theorem signRange92832 : Checked (pieceOK sweep) 92832 92864 :=
  checked_range _ 92832 32 (by decide +kernel)
private theorem signRange92864 : Checked (pieceOK sweep) 92864 92896 :=
  checked_range _ 92864 32 (by decide +kernel)
private theorem signRange92896 : Checked (pieceOK sweep) 92896 92928 :=
  checked_range _ 92896 32 (by decide +kernel)
private theorem signRange92928 : Checked (pieceOK sweep) 92928 92960 :=
  checked_range _ 92928 32 (by decide +kernel)
private theorem signRange92960 : Checked (pieceOK sweep) 92960 92992 :=
  checked_range _ 92960 32 (by decide +kernel)
private theorem signRange92992 : Checked (pieceOK sweep) 92992 93024 :=
  checked_range _ 92992 32 (by decide +kernel)
private theorem signRange93024 : Checked (pieceOK sweep) 93024 93056 :=
  checked_range _ 93024 32 (by decide +kernel)
private theorem signRange93056 : Checked (pieceOK sweep) 93056 93088 :=
  checked_range _ 93056 32 (by decide +kernel)
private theorem signRange93088 : Checked (pieceOK sweep) 93088 93120 :=
  checked_range _ 93088 32 (by decide +kernel)
private theorem signRange93120 : Checked (pieceOK sweep) 93120 93152 :=
  checked_range _ 93120 32 (by decide +kernel)
private theorem signRange93152 : Checked (pieceOK sweep) 93152 93184 :=
  checked_range _ 93152 32 (by decide +kernel)
theorem signBlock90 : Checked (pieceOK sweep) 92160 93184 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange92160 signRange92192) (Sweep.Checked.join signRange92224 signRange92256)) (Sweep.Checked.join (Sweep.Checked.join signRange92288 signRange92320) (Sweep.Checked.join signRange92352 signRange92384))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange92416 signRange92448) (Sweep.Checked.join signRange92480 signRange92512)) (Sweep.Checked.join (Sweep.Checked.join signRange92544 signRange92576) (Sweep.Checked.join signRange92608 signRange92640)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange92672 signRange92704) (Sweep.Checked.join signRange92736 signRange92768)) (Sweep.Checked.join (Sweep.Checked.join signRange92800 signRange92832) (Sweep.Checked.join signRange92864 signRange92896))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange92928 signRange92960) (Sweep.Checked.join signRange92992 signRange93024)) (Sweep.Checked.join (Sweep.Checked.join signRange93056 signRange93088) (Sweep.Checked.join signRange93120 signRange93152)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
