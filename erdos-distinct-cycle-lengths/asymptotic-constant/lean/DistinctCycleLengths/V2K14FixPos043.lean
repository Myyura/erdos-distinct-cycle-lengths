module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange44032 : Checked (pieceOK sweep) 44032 44064 :=
  checked_range _ 44032 32 (by decide +kernel)
private theorem signRange44064 : Checked (pieceOK sweep) 44064 44096 :=
  checked_range _ 44064 32 (by decide +kernel)
private theorem signRange44096 : Checked (pieceOK sweep) 44096 44128 :=
  checked_range _ 44096 32 (by decide +kernel)
private theorem signRange44128 : Checked (pieceOK sweep) 44128 44160 :=
  checked_range _ 44128 32 (by decide +kernel)
private theorem signRange44160 : Checked (pieceOK sweep) 44160 44192 :=
  checked_range _ 44160 32 (by decide +kernel)
private theorem signRange44192 : Checked (pieceOK sweep) 44192 44224 :=
  checked_range _ 44192 32 (by decide +kernel)
private theorem signRange44224 : Checked (pieceOK sweep) 44224 44256 :=
  checked_range _ 44224 32 (by decide +kernel)
private theorem signRange44256 : Checked (pieceOK sweep) 44256 44288 :=
  checked_range _ 44256 32 (by decide +kernel)
private theorem signRange44288 : Checked (pieceOK sweep) 44288 44320 :=
  checked_range _ 44288 32 (by decide +kernel)
private theorem signRange44320 : Checked (pieceOK sweep) 44320 44352 :=
  checked_range _ 44320 32 (by decide +kernel)
private theorem signRange44352 : Checked (pieceOK sweep) 44352 44384 :=
  checked_range _ 44352 32 (by decide +kernel)
private theorem signRange44384 : Checked (pieceOK sweep) 44384 44416 :=
  checked_range _ 44384 32 (by decide +kernel)
private theorem signRange44416 : Checked (pieceOK sweep) 44416 44448 :=
  checked_range _ 44416 32 (by decide +kernel)
private theorem signRange44448 : Checked (pieceOK sweep) 44448 44480 :=
  checked_range _ 44448 32 (by decide +kernel)
private theorem signRange44480 : Checked (pieceOK sweep) 44480 44512 :=
  checked_range _ 44480 32 (by decide +kernel)
private theorem signRange44512 : Checked (pieceOK sweep) 44512 44544 :=
  checked_range _ 44512 32 (by decide +kernel)
private theorem signRange44544 : Checked (pieceOK sweep) 44544 44576 :=
  checked_range _ 44544 32 (by decide +kernel)
private theorem signRange44576 : Checked (pieceOK sweep) 44576 44608 :=
  checked_range _ 44576 32 (by decide +kernel)
private theorem signRange44608 : Checked (pieceOK sweep) 44608 44640 :=
  checked_range _ 44608 32 (by decide +kernel)
private theorem signRange44640 : Checked (pieceOK sweep) 44640 44672 :=
  checked_range _ 44640 32 (by decide +kernel)
private theorem signRange44672 : Checked (pieceOK sweep) 44672 44704 :=
  checked_range _ 44672 32 (by decide +kernel)
private theorem signRange44704 : Checked (pieceOK sweep) 44704 44736 :=
  checked_range _ 44704 32 (by decide +kernel)
private theorem signRange44736 : Checked (pieceOK sweep) 44736 44768 :=
  checked_range _ 44736 32 (by decide +kernel)
private theorem signRange44768 : Checked (pieceOK sweep) 44768 44800 :=
  checked_range _ 44768 32 (by decide +kernel)
private theorem signRange44800 : Checked (pieceOK sweep) 44800 44832 :=
  checked_range _ 44800 32 (by decide +kernel)
private theorem signRange44832 : Checked (pieceOK sweep) 44832 44864 :=
  checked_range _ 44832 32 (by decide +kernel)
private theorem signRange44864 : Checked (pieceOK sweep) 44864 44896 :=
  checked_range _ 44864 32 (by decide +kernel)
private theorem signRange44896 : Checked (pieceOK sweep) 44896 44928 :=
  checked_range _ 44896 32 (by decide +kernel)
private theorem signRange44928 : Checked (pieceOK sweep) 44928 44960 :=
  checked_range _ 44928 32 (by decide +kernel)
private theorem signRange44960 : Checked (pieceOK sweep) 44960 44992 :=
  checked_range _ 44960 32 (by decide +kernel)
private theorem signRange44992 : Checked (pieceOK sweep) 44992 45024 :=
  checked_range _ 44992 32 (by decide +kernel)
private theorem signRange45024 : Checked (pieceOK sweep) 45024 45056 :=
  checked_range _ 45024 32 (by decide +kernel)
theorem signBlock43 : Checked (pieceOK sweep) 44032 45056 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange44032 signRange44064) (Sweep.Checked.join signRange44096 signRange44128)) (Sweep.Checked.join (Sweep.Checked.join signRange44160 signRange44192) (Sweep.Checked.join signRange44224 signRange44256))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange44288 signRange44320) (Sweep.Checked.join signRange44352 signRange44384)) (Sweep.Checked.join (Sweep.Checked.join signRange44416 signRange44448) (Sweep.Checked.join signRange44480 signRange44512)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange44544 signRange44576) (Sweep.Checked.join signRange44608 signRange44640)) (Sweep.Checked.join (Sweep.Checked.join signRange44672 signRange44704) (Sweep.Checked.join signRange44736 signRange44768))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange44800 signRange44832) (Sweep.Checked.join signRange44864 signRange44896)) (Sweep.Checked.join (Sweep.Checked.join signRange44928 signRange44960) (Sweep.Checked.join signRange44992 signRange45024)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
