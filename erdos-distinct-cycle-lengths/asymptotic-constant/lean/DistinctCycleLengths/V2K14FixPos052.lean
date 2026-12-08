module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange53248 : Checked (pieceOK sweep) 53248 53280 :=
  checked_range _ 53248 32 (by decide +kernel)
private theorem signRange53280 : Checked (pieceOK sweep) 53280 53312 :=
  checked_range _ 53280 32 (by decide +kernel)
private theorem signRange53312 : Checked (pieceOK sweep) 53312 53344 :=
  checked_range _ 53312 32 (by decide +kernel)
private theorem signRange53344 : Checked (pieceOK sweep) 53344 53376 :=
  checked_range _ 53344 32 (by decide +kernel)
private theorem signRange53376 : Checked (pieceOK sweep) 53376 53408 :=
  checked_range _ 53376 32 (by decide +kernel)
private theorem signRange53408 : Checked (pieceOK sweep) 53408 53440 :=
  checked_range _ 53408 32 (by decide +kernel)
private theorem signRange53440 : Checked (pieceOK sweep) 53440 53472 :=
  checked_range _ 53440 32 (by decide +kernel)
private theorem signRange53472 : Checked (pieceOK sweep) 53472 53504 :=
  checked_range _ 53472 32 (by decide +kernel)
private theorem signRange53504 : Checked (pieceOK sweep) 53504 53536 :=
  checked_range _ 53504 32 (by decide +kernel)
private theorem signRange53536 : Checked (pieceOK sweep) 53536 53568 :=
  checked_range _ 53536 32 (by decide +kernel)
private theorem signRange53568 : Checked (pieceOK sweep) 53568 53600 :=
  checked_range _ 53568 32 (by decide +kernel)
private theorem signRange53600 : Checked (pieceOK sweep) 53600 53632 :=
  checked_range _ 53600 32 (by decide +kernel)
private theorem signRange53632 : Checked (pieceOK sweep) 53632 53664 :=
  checked_range _ 53632 32 (by decide +kernel)
private theorem signRange53664 : Checked (pieceOK sweep) 53664 53696 :=
  checked_range _ 53664 32 (by decide +kernel)
private theorem signRange53696 : Checked (pieceOK sweep) 53696 53728 :=
  checked_range _ 53696 32 (by decide +kernel)
private theorem signRange53728 : Checked (pieceOK sweep) 53728 53760 :=
  checked_range _ 53728 32 (by decide +kernel)
private theorem signRange53760 : Checked (pieceOK sweep) 53760 53792 :=
  checked_range _ 53760 32 (by decide +kernel)
private theorem signRange53792 : Checked (pieceOK sweep) 53792 53824 :=
  checked_range _ 53792 32 (by decide +kernel)
private theorem signRange53824 : Checked (pieceOK sweep) 53824 53856 :=
  checked_range _ 53824 32 (by decide +kernel)
private theorem signRange53856 : Checked (pieceOK sweep) 53856 53888 :=
  checked_range _ 53856 32 (by decide +kernel)
private theorem signRange53888 : Checked (pieceOK sweep) 53888 53920 :=
  checked_range _ 53888 32 (by decide +kernel)
private theorem signRange53920 : Checked (pieceOK sweep) 53920 53952 :=
  checked_range _ 53920 32 (by decide +kernel)
private theorem signRange53952 : Checked (pieceOK sweep) 53952 53984 :=
  checked_range _ 53952 32 (by decide +kernel)
private theorem signRange53984 : Checked (pieceOK sweep) 53984 54016 :=
  checked_range _ 53984 32 (by decide +kernel)
private theorem signRange54016 : Checked (pieceOK sweep) 54016 54048 :=
  checked_range _ 54016 32 (by decide +kernel)
private theorem signRange54048 : Checked (pieceOK sweep) 54048 54080 :=
  checked_range _ 54048 32 (by decide +kernel)
private theorem signRange54080 : Checked (pieceOK sweep) 54080 54112 :=
  checked_range _ 54080 32 (by decide +kernel)
private theorem signRange54112 : Checked (pieceOK sweep) 54112 54144 :=
  checked_range _ 54112 32 (by decide +kernel)
private theorem signRange54144 : Checked (pieceOK sweep) 54144 54176 :=
  checked_range _ 54144 32 (by decide +kernel)
private theorem signRange54176 : Checked (pieceOK sweep) 54176 54208 :=
  checked_range _ 54176 32 (by decide +kernel)
private theorem signRange54208 : Checked (pieceOK sweep) 54208 54240 :=
  checked_range _ 54208 32 (by decide +kernel)
private theorem signRange54240 : Checked (pieceOK sweep) 54240 54272 :=
  checked_range _ 54240 32 (by decide +kernel)
theorem signBlock52 : Checked (pieceOK sweep) 53248 54272 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange53248 signRange53280) (Sweep.Checked.join signRange53312 signRange53344)) (Sweep.Checked.join (Sweep.Checked.join signRange53376 signRange53408) (Sweep.Checked.join signRange53440 signRange53472))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange53504 signRange53536) (Sweep.Checked.join signRange53568 signRange53600)) (Sweep.Checked.join (Sweep.Checked.join signRange53632 signRange53664) (Sweep.Checked.join signRange53696 signRange53728)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange53760 signRange53792) (Sweep.Checked.join signRange53824 signRange53856)) (Sweep.Checked.join (Sweep.Checked.join signRange53888 signRange53920) (Sweep.Checked.join signRange53952 signRange53984))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange54016 signRange54048) (Sweep.Checked.join signRange54080 signRange54112)) (Sweep.Checked.join (Sweep.Checked.join signRange54144 signRange54176) (Sweep.Checked.join signRange54208 signRange54240)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
