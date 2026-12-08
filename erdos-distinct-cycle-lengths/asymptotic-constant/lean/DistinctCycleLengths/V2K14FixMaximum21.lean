module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange21504 : Checked (rawOK sweep capLookup) 21504 21536 :=
  checked_range _ 21504 32 (by decide +kernel)
private theorem maximumRange21536 : Checked (rawOK sweep capLookup) 21536 21568 :=
  checked_range _ 21536 32 (by decide +kernel)
private theorem maximumRange21568 : Checked (rawOK sweep capLookup) 21568 21600 :=
  checked_range _ 21568 32 (by decide +kernel)
private theorem maximumRange21600 : Checked (rawOK sweep capLookup) 21600 21632 :=
  checked_range _ 21600 32 (by decide +kernel)
private theorem maximumRange21632 : Checked (rawOK sweep capLookup) 21632 21664 :=
  checked_range _ 21632 32 (by decide +kernel)
private theorem maximumRange21664 : Checked (rawOK sweep capLookup) 21664 21696 :=
  checked_range _ 21664 32 (by decide +kernel)
private theorem maximumRange21696 : Checked (rawOK sweep capLookup) 21696 21728 :=
  checked_range _ 21696 32 (by decide +kernel)
private theorem maximumRange21728 : Checked (rawOK sweep capLookup) 21728 21760 :=
  checked_range _ 21728 32 (by decide +kernel)
private theorem maximumRange21760 : Checked (rawOK sweep capLookup) 21760 21792 :=
  checked_range _ 21760 32 (by decide +kernel)
private theorem maximumRange21792 : Checked (rawOK sweep capLookup) 21792 21824 :=
  checked_range _ 21792 32 (by decide +kernel)
private theorem maximumRange21824 : Checked (rawOK sweep capLookup) 21824 21856 :=
  checked_range _ 21824 32 (by decide +kernel)
private theorem maximumRange21856 : Checked (rawOK sweep capLookup) 21856 21888 :=
  checked_range _ 21856 32 (by decide +kernel)
private theorem maximumRange21888 : Checked (rawOK sweep capLookup) 21888 21920 :=
  checked_range _ 21888 32 (by decide +kernel)
private theorem maximumRange21920 : Checked (rawOK sweep capLookup) 21920 21952 :=
  checked_range _ 21920 32 (by decide +kernel)
private theorem maximumRange21952 : Checked (rawOK sweep capLookup) 21952 21984 :=
  checked_range _ 21952 32 (by decide +kernel)
private theorem maximumRange21984 : Checked (rawOK sweep capLookup) 21984 22016 :=
  checked_range _ 21984 32 (by decide +kernel)
private theorem maximumRange22016 : Checked (rawOK sweep capLookup) 22016 22048 :=
  checked_range _ 22016 32 (by decide +kernel)
private theorem maximumRange22048 : Checked (rawOK sweep capLookup) 22048 22080 :=
  checked_range _ 22048 32 (by decide +kernel)
private theorem maximumRange22080 : Checked (rawOK sweep capLookup) 22080 22112 :=
  checked_range _ 22080 32 (by decide +kernel)
private theorem maximumRange22112 : Checked (rawOK sweep capLookup) 22112 22144 :=
  checked_range _ 22112 32 (by decide +kernel)
private theorem maximumRange22144 : Checked (rawOK sweep capLookup) 22144 22176 :=
  checked_range _ 22144 32 (by decide +kernel)
private theorem maximumRange22176 : Checked (rawOK sweep capLookup) 22176 22208 :=
  checked_range _ 22176 32 (by decide +kernel)
private theorem maximumRange22208 : Checked (rawOK sweep capLookup) 22208 22240 :=
  checked_range _ 22208 32 (by decide +kernel)
private theorem maximumRange22240 : Checked (rawOK sweep capLookup) 22240 22272 :=
  checked_range _ 22240 32 (by decide +kernel)
private theorem maximumRange22272 : Checked (rawOK sweep capLookup) 22272 22304 :=
  checked_range _ 22272 32 (by decide +kernel)
private theorem maximumRange22304 : Checked (rawOK sweep capLookup) 22304 22336 :=
  checked_range _ 22304 32 (by decide +kernel)
private theorem maximumRange22336 : Checked (rawOK sweep capLookup) 22336 22368 :=
  checked_range _ 22336 32 (by decide +kernel)
private theorem maximumRange22368 : Checked (rawOK sweep capLookup) 22368 22400 :=
  checked_range _ 22368 32 (by decide +kernel)
private theorem maximumRange22400 : Checked (rawOK sweep capLookup) 22400 22432 :=
  checked_range _ 22400 32 (by decide +kernel)
private theorem maximumRange22432 : Checked (rawOK sweep capLookup) 22432 22464 :=
  checked_range _ 22432 32 (by decide +kernel)
private theorem maximumRange22464 : Checked (rawOK sweep capLookup) 22464 22496 :=
  checked_range _ 22464 32 (by decide +kernel)
private theorem maximumRange22496 : Checked (rawOK sweep capLookup) 22496 22528 :=
  checked_range _ 22496 32 (by decide +kernel)
theorem maximum21 : Checked (rawOK sweep capLookup) 21504 22528 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange21504 maximumRange21536) (Sweep.Checked.join maximumRange21568 maximumRange21600)) (Sweep.Checked.join (Sweep.Checked.join maximumRange21632 maximumRange21664) (Sweep.Checked.join maximumRange21696 maximumRange21728))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange21760 maximumRange21792) (Sweep.Checked.join maximumRange21824 maximumRange21856)) (Sweep.Checked.join (Sweep.Checked.join maximumRange21888 maximumRange21920) (Sweep.Checked.join maximumRange21952 maximumRange21984)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange22016 maximumRange22048) (Sweep.Checked.join maximumRange22080 maximumRange22112)) (Sweep.Checked.join (Sweep.Checked.join maximumRange22144 maximumRange22176) (Sweep.Checked.join maximumRange22208 maximumRange22240))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange22272 maximumRange22304) (Sweep.Checked.join maximumRange22336 maximumRange22368)) (Sweep.Checked.join (Sweep.Checked.join maximumRange22400 maximumRange22432) (Sweep.Checked.join maximumRange22464 maximumRange22496)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
