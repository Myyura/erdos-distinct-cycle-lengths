module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange93184 : Checked (pieceOK sweep) 93184 93216 :=
  checked_range _ 93184 32 (by decide +kernel)
private theorem signRange93216 : Checked (pieceOK sweep) 93216 93248 :=
  checked_range _ 93216 32 (by decide +kernel)
private theorem signRange93248 : Checked (pieceOK sweep) 93248 93280 :=
  checked_range _ 93248 32 (by decide +kernel)
private theorem signRange93280 : Checked (pieceOK sweep) 93280 93312 :=
  checked_range _ 93280 32 (by decide +kernel)
private theorem signRange93312 : Checked (pieceOK sweep) 93312 93344 :=
  checked_range _ 93312 32 (by decide +kernel)
private theorem signRange93344 : Checked (pieceOK sweep) 93344 93376 :=
  checked_range _ 93344 32 (by decide +kernel)
private theorem signRange93376 : Checked (pieceOK sweep) 93376 93408 :=
  checked_range _ 93376 32 (by decide +kernel)
private theorem signRange93408 : Checked (pieceOK sweep) 93408 93440 :=
  checked_range _ 93408 32 (by decide +kernel)
private theorem signRange93440 : Checked (pieceOK sweep) 93440 93472 :=
  checked_range _ 93440 32 (by decide +kernel)
private theorem signRange93472 : Checked (pieceOK sweep) 93472 93504 :=
  checked_range _ 93472 32 (by decide +kernel)
private theorem signRange93504 : Checked (pieceOK sweep) 93504 93536 :=
  checked_range _ 93504 32 (by decide +kernel)
private theorem signRange93536 : Checked (pieceOK sweep) 93536 93568 :=
  checked_range _ 93536 32 (by decide +kernel)
private theorem signRange93568 : Checked (pieceOK sweep) 93568 93600 :=
  checked_range _ 93568 32 (by decide +kernel)
private theorem signRange93600 : Checked (pieceOK sweep) 93600 93632 :=
  checked_range _ 93600 32 (by decide +kernel)
private theorem signRange93632 : Checked (pieceOK sweep) 93632 93664 :=
  checked_range _ 93632 32 (by decide +kernel)
private theorem signRange93664 : Checked (pieceOK sweep) 93664 93696 :=
  checked_range _ 93664 32 (by decide +kernel)
private theorem signRange93696 : Checked (pieceOK sweep) 93696 93728 :=
  checked_range _ 93696 32 (by decide +kernel)
private theorem signRange93728 : Checked (pieceOK sweep) 93728 93760 :=
  checked_range _ 93728 32 (by decide +kernel)
private theorem signRange93760 : Checked (pieceOK sweep) 93760 93792 :=
  checked_range _ 93760 32 (by decide +kernel)
private theorem signRange93792 : Checked (pieceOK sweep) 93792 93824 :=
  checked_range _ 93792 32 (by decide +kernel)
private theorem signRange93824 : Checked (pieceOK sweep) 93824 93856 :=
  checked_range _ 93824 32 (by decide +kernel)
private theorem signRange93856 : Checked (pieceOK sweep) 93856 93888 :=
  checked_range _ 93856 32 (by decide +kernel)
private theorem signRange93888 : Checked (pieceOK sweep) 93888 93920 :=
  checked_range _ 93888 32 (by decide +kernel)
private theorem signRange93920 : Checked (pieceOK sweep) 93920 93952 :=
  checked_range _ 93920 32 (by decide +kernel)
private theorem signRange93952 : Checked (pieceOK sweep) 93952 93984 :=
  checked_range _ 93952 32 (by decide +kernel)
private theorem signRange93984 : Checked (pieceOK sweep) 93984 94016 :=
  checked_range _ 93984 32 (by decide +kernel)
private theorem signRange94016 : Checked (pieceOK sweep) 94016 94048 :=
  checked_range _ 94016 32 (by decide +kernel)
private theorem signRange94048 : Checked (pieceOK sweep) 94048 94080 :=
  checked_range _ 94048 32 (by decide +kernel)
private theorem signRange94080 : Checked (pieceOK sweep) 94080 94112 :=
  checked_range _ 94080 32 (by decide +kernel)
private theorem signRange94112 : Checked (pieceOK sweep) 94112 94144 :=
  checked_range _ 94112 32 (by decide +kernel)
private theorem signRange94144 : Checked (pieceOK sweep) 94144 94176 :=
  checked_range _ 94144 32 (by decide +kernel)
private theorem signRange94176 : Checked (pieceOK sweep) 94176 94208 :=
  checked_range _ 94176 32 (by decide +kernel)
theorem signBlock91 : Checked (pieceOK sweep) 93184 94208 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange93184 signRange93216) (Sweep.Checked.join signRange93248 signRange93280)) (Sweep.Checked.join (Sweep.Checked.join signRange93312 signRange93344) (Sweep.Checked.join signRange93376 signRange93408))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange93440 signRange93472) (Sweep.Checked.join signRange93504 signRange93536)) (Sweep.Checked.join (Sweep.Checked.join signRange93568 signRange93600) (Sweep.Checked.join signRange93632 signRange93664)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange93696 signRange93728) (Sweep.Checked.join signRange93760 signRange93792)) (Sweep.Checked.join (Sweep.Checked.join signRange93824 signRange93856) (Sweep.Checked.join signRange93888 signRange93920))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange93952 signRange93984) (Sweep.Checked.join signRange94016 signRange94048)) (Sweep.Checked.join (Sweep.Checked.join signRange94080 signRange94112) (Sweep.Checked.join signRange94144 signRange94176)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
