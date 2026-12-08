module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange29696 : Checked (pieceOK sweep) 29696 29728 :=
  checked_range _ 29696 32 (by decide +kernel)
private theorem signRange29728 : Checked (pieceOK sweep) 29728 29760 :=
  checked_range _ 29728 32 (by decide +kernel)
private theorem signRange29760 : Checked (pieceOK sweep) 29760 29792 :=
  checked_range _ 29760 32 (by decide +kernel)
private theorem signRange29792 : Checked (pieceOK sweep) 29792 29824 :=
  checked_range _ 29792 32 (by decide +kernel)
private theorem signRange29824 : Checked (pieceOK sweep) 29824 29856 :=
  checked_range _ 29824 32 (by decide +kernel)
private theorem signRange29856 : Checked (pieceOK sweep) 29856 29888 :=
  checked_range _ 29856 32 (by decide +kernel)
private theorem signRange29888 : Checked (pieceOK sweep) 29888 29920 :=
  checked_range _ 29888 32 (by decide +kernel)
private theorem signRange29920 : Checked (pieceOK sweep) 29920 29952 :=
  checked_range _ 29920 32 (by decide +kernel)
private theorem signRange29952 : Checked (pieceOK sweep) 29952 29984 :=
  checked_range _ 29952 32 (by decide +kernel)
private theorem signRange29984 : Checked (pieceOK sweep) 29984 30016 :=
  checked_range _ 29984 32 (by decide +kernel)
private theorem signRange30016 : Checked (pieceOK sweep) 30016 30048 :=
  checked_range _ 30016 32 (by decide +kernel)
private theorem signRange30048 : Checked (pieceOK sweep) 30048 30080 :=
  checked_range _ 30048 32 (by decide +kernel)
private theorem signRange30080 : Checked (pieceOK sweep) 30080 30112 :=
  checked_range _ 30080 32 (by decide +kernel)
private theorem signRange30112 : Checked (pieceOK sweep) 30112 30144 :=
  checked_range _ 30112 32 (by decide +kernel)
private theorem signRange30144 : Checked (pieceOK sweep) 30144 30176 :=
  checked_range _ 30144 32 (by decide +kernel)
private theorem signRange30176 : Checked (pieceOK sweep) 30176 30208 :=
  checked_range _ 30176 32 (by decide +kernel)
private theorem signRange30208 : Checked (pieceOK sweep) 30208 30240 :=
  checked_range _ 30208 32 (by decide +kernel)
private theorem signRange30240 : Checked (pieceOK sweep) 30240 30272 :=
  checked_range _ 30240 32 (by decide +kernel)
private theorem signRange30272 : Checked (pieceOK sweep) 30272 30304 :=
  checked_range _ 30272 32 (by decide +kernel)
private theorem signRange30304 : Checked (pieceOK sweep) 30304 30336 :=
  checked_range _ 30304 32 (by decide +kernel)
private theorem signRange30336 : Checked (pieceOK sweep) 30336 30368 :=
  checked_range _ 30336 32 (by decide +kernel)
private theorem signRange30368 : Checked (pieceOK sweep) 30368 30400 :=
  checked_range _ 30368 32 (by decide +kernel)
private theorem signRange30400 : Checked (pieceOK sweep) 30400 30432 :=
  checked_range _ 30400 32 (by decide +kernel)
private theorem signRange30432 : Checked (pieceOK sweep) 30432 30464 :=
  checked_range _ 30432 32 (by decide +kernel)
private theorem signRange30464 : Checked (pieceOK sweep) 30464 30496 :=
  checked_range _ 30464 32 (by decide +kernel)
private theorem signRange30496 : Checked (pieceOK sweep) 30496 30528 :=
  checked_range _ 30496 32 (by decide +kernel)
private theorem signRange30528 : Checked (pieceOK sweep) 30528 30560 :=
  checked_range _ 30528 32 (by decide +kernel)
private theorem signRange30560 : Checked (pieceOK sweep) 30560 30592 :=
  checked_range _ 30560 32 (by decide +kernel)
private theorem signRange30592 : Checked (pieceOK sweep) 30592 30624 :=
  checked_range _ 30592 32 (by decide +kernel)
private theorem signRange30624 : Checked (pieceOK sweep) 30624 30656 :=
  checked_range _ 30624 32 (by decide +kernel)
private theorem signRange30656 : Checked (pieceOK sweep) 30656 30688 :=
  checked_range _ 30656 32 (by decide +kernel)
private theorem signRange30688 : Checked (pieceOK sweep) 30688 30720 :=
  checked_range _ 30688 32 (by decide +kernel)
theorem signBlock29 : Checked (pieceOK sweep) 29696 30720 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange29696 signRange29728) (Sweep.Checked.join signRange29760 signRange29792)) (Sweep.Checked.join (Sweep.Checked.join signRange29824 signRange29856) (Sweep.Checked.join signRange29888 signRange29920))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange29952 signRange29984) (Sweep.Checked.join signRange30016 signRange30048)) (Sweep.Checked.join (Sweep.Checked.join signRange30080 signRange30112) (Sweep.Checked.join signRange30144 signRange30176)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange30208 signRange30240) (Sweep.Checked.join signRange30272 signRange30304)) (Sweep.Checked.join (Sweep.Checked.join signRange30336 signRange30368) (Sweep.Checked.join signRange30400 signRange30432))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange30464 signRange30496) (Sweep.Checked.join signRange30528 signRange30560)) (Sweep.Checked.join (Sweep.Checked.join signRange30592 signRange30624) (Sweep.Checked.join signRange30656 signRange30688)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
