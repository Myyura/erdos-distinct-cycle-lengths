module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange41984 : Checked (pieceOK sweep) 41984 42016 :=
  checked_range _ 41984 32 (by decide +kernel)
private theorem signRange42016 : Checked (pieceOK sweep) 42016 42048 :=
  checked_range _ 42016 32 (by decide +kernel)
private theorem signRange42048 : Checked (pieceOK sweep) 42048 42080 :=
  checked_range _ 42048 32 (by decide +kernel)
private theorem signRange42080 : Checked (pieceOK sweep) 42080 42112 :=
  checked_range _ 42080 32 (by decide +kernel)
private theorem signRange42112 : Checked (pieceOK sweep) 42112 42144 :=
  checked_range _ 42112 32 (by decide +kernel)
private theorem signRange42144 : Checked (pieceOK sweep) 42144 42176 :=
  checked_range _ 42144 32 (by decide +kernel)
private theorem signRange42176 : Checked (pieceOK sweep) 42176 42208 :=
  checked_range _ 42176 32 (by decide +kernel)
private theorem signRange42208 : Checked (pieceOK sweep) 42208 42240 :=
  checked_range _ 42208 32 (by decide +kernel)
private theorem signRange42240 : Checked (pieceOK sweep) 42240 42272 :=
  checked_range _ 42240 32 (by decide +kernel)
private theorem signRange42272 : Checked (pieceOK sweep) 42272 42304 :=
  checked_range _ 42272 32 (by decide +kernel)
private theorem signRange42304 : Checked (pieceOK sweep) 42304 42336 :=
  checked_range _ 42304 32 (by decide +kernel)
private theorem signRange42336 : Checked (pieceOK sweep) 42336 42368 :=
  checked_range _ 42336 32 (by decide +kernel)
private theorem signRange42368 : Checked (pieceOK sweep) 42368 42400 :=
  checked_range _ 42368 32 (by decide +kernel)
private theorem signRange42400 : Checked (pieceOK sweep) 42400 42432 :=
  checked_range _ 42400 32 (by decide +kernel)
private theorem signRange42432 : Checked (pieceOK sweep) 42432 42464 :=
  checked_range _ 42432 32 (by decide +kernel)
private theorem signRange42464 : Checked (pieceOK sweep) 42464 42496 :=
  checked_range _ 42464 32 (by decide +kernel)
private theorem signRange42496 : Checked (pieceOK sweep) 42496 42528 :=
  checked_range _ 42496 32 (by decide +kernel)
private theorem signRange42528 : Checked (pieceOK sweep) 42528 42560 :=
  checked_range _ 42528 32 (by decide +kernel)
private theorem signRange42560 : Checked (pieceOK sweep) 42560 42592 :=
  checked_range _ 42560 32 (by decide +kernel)
private theorem signRange42592 : Checked (pieceOK sweep) 42592 42624 :=
  checked_range _ 42592 32 (by decide +kernel)
private theorem signRange42624 : Checked (pieceOK sweep) 42624 42656 :=
  checked_range _ 42624 32 (by decide +kernel)
private theorem signRange42656 : Checked (pieceOK sweep) 42656 42688 :=
  checked_range _ 42656 32 (by decide +kernel)
private theorem signRange42688 : Checked (pieceOK sweep) 42688 42720 :=
  checked_range _ 42688 32 (by decide +kernel)
private theorem signRange42720 : Checked (pieceOK sweep) 42720 42752 :=
  checked_range _ 42720 32 (by decide +kernel)
private theorem signRange42752 : Checked (pieceOK sweep) 42752 42784 :=
  checked_range _ 42752 32 (by decide +kernel)
private theorem signRange42784 : Checked (pieceOK sweep) 42784 42816 :=
  checked_range _ 42784 32 (by decide +kernel)
private theorem signRange42816 : Checked (pieceOK sweep) 42816 42848 :=
  checked_range _ 42816 32 (by decide +kernel)
private theorem signRange42848 : Checked (pieceOK sweep) 42848 42880 :=
  checked_range _ 42848 32 (by decide +kernel)
private theorem signRange42880 : Checked (pieceOK sweep) 42880 42912 :=
  checked_range _ 42880 32 (by decide +kernel)
private theorem signRange42912 : Checked (pieceOK sweep) 42912 42944 :=
  checked_range _ 42912 32 (by decide +kernel)
private theorem signRange42944 : Checked (pieceOK sweep) 42944 42976 :=
  checked_range _ 42944 32 (by decide +kernel)
private theorem signRange42976 : Checked (pieceOK sweep) 42976 43008 :=
  checked_range _ 42976 32 (by decide +kernel)
theorem signBlock41 : Checked (pieceOK sweep) 41984 43008 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange41984 signRange42016) (Sweep.Checked.join signRange42048 signRange42080)) (Sweep.Checked.join (Sweep.Checked.join signRange42112 signRange42144) (Sweep.Checked.join signRange42176 signRange42208))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange42240 signRange42272) (Sweep.Checked.join signRange42304 signRange42336)) (Sweep.Checked.join (Sweep.Checked.join signRange42368 signRange42400) (Sweep.Checked.join signRange42432 signRange42464)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange42496 signRange42528) (Sweep.Checked.join signRange42560 signRange42592)) (Sweep.Checked.join (Sweep.Checked.join signRange42624 signRange42656) (Sweep.Checked.join signRange42688 signRange42720))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange42752 signRange42784) (Sweep.Checked.join signRange42816 signRange42848)) (Sweep.Checked.join (Sweep.Checked.join signRange42880 signRange42912) (Sweep.Checked.join signRange42944 signRange42976)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
