module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange33792 : Checked (rawOK sweep capLookup) 33792 33824 :=
  checked_range _ 33792 32 (by decide +kernel)
private theorem maximumRange33824 : Checked (rawOK sweep capLookup) 33824 33856 :=
  checked_range _ 33824 32 (by decide +kernel)
private theorem maximumRange33856 : Checked (rawOK sweep capLookup) 33856 33888 :=
  checked_range _ 33856 32 (by decide +kernel)
private theorem maximumRange33888 : Checked (rawOK sweep capLookup) 33888 33920 :=
  checked_range _ 33888 32 (by decide +kernel)
private theorem maximumRange33920 : Checked (rawOK sweep capLookup) 33920 33952 :=
  checked_range _ 33920 32 (by decide +kernel)
private theorem maximumRange33952 : Checked (rawOK sweep capLookup) 33952 33984 :=
  checked_range _ 33952 32 (by decide +kernel)
private theorem maximumRange33984 : Checked (rawOK sweep capLookup) 33984 34016 :=
  checked_range _ 33984 32 (by decide +kernel)
private theorem maximumRange34016 : Checked (rawOK sweep capLookup) 34016 34048 :=
  checked_range _ 34016 32 (by decide +kernel)
private theorem maximumRange34048 : Checked (rawOK sweep capLookup) 34048 34080 :=
  checked_range _ 34048 32 (by decide +kernel)
private theorem maximumRange34080 : Checked (rawOK sweep capLookup) 34080 34112 :=
  checked_range _ 34080 32 (by decide +kernel)
private theorem maximumRange34112 : Checked (rawOK sweep capLookup) 34112 34144 :=
  checked_range _ 34112 32 (by decide +kernel)
private theorem maximumRange34144 : Checked (rawOK sweep capLookup) 34144 34176 :=
  checked_range _ 34144 32 (by decide +kernel)
private theorem maximumRange34176 : Checked (rawOK sweep capLookup) 34176 34208 :=
  checked_range _ 34176 32 (by decide +kernel)
private theorem maximumRange34208 : Checked (rawOK sweep capLookup) 34208 34240 :=
  checked_range _ 34208 32 (by decide +kernel)
private theorem maximumRange34240 : Checked (rawOK sweep capLookup) 34240 34272 :=
  checked_range _ 34240 32 (by decide +kernel)
private theorem maximumRange34272 : Checked (rawOK sweep capLookup) 34272 34304 :=
  checked_range _ 34272 32 (by decide +kernel)
private theorem maximumRange34304 : Checked (rawOK sweep capLookup) 34304 34336 :=
  checked_range _ 34304 32 (by decide +kernel)
private theorem maximumRange34336 : Checked (rawOK sweep capLookup) 34336 34368 :=
  checked_range _ 34336 32 (by decide +kernel)
private theorem maximumRange34368 : Checked (rawOK sweep capLookup) 34368 34400 :=
  checked_range _ 34368 32 (by decide +kernel)
private theorem maximumRange34400 : Checked (rawOK sweep capLookup) 34400 34432 :=
  checked_range _ 34400 32 (by decide +kernel)
private theorem maximumRange34432 : Checked (rawOK sweep capLookup) 34432 34464 :=
  checked_range _ 34432 32 (by decide +kernel)
private theorem maximumRange34464 : Checked (rawOK sweep capLookup) 34464 34496 :=
  checked_range _ 34464 32 (by decide +kernel)
private theorem maximumRange34496 : Checked (rawOK sweep capLookup) 34496 34528 :=
  checked_range _ 34496 32 (by decide +kernel)
private theorem maximumRange34528 : Checked (rawOK sweep capLookup) 34528 34560 :=
  checked_range _ 34528 32 (by decide +kernel)
private theorem maximumRange34560 : Checked (rawOK sweep capLookup) 34560 34592 :=
  checked_range _ 34560 32 (by decide +kernel)
private theorem maximumRange34592 : Checked (rawOK sweep capLookup) 34592 34624 :=
  checked_range _ 34592 32 (by decide +kernel)
private theorem maximumRange34624 : Checked (rawOK sweep capLookup) 34624 34656 :=
  checked_range _ 34624 32 (by decide +kernel)
private theorem maximumRange34656 : Checked (rawOK sweep capLookup) 34656 34688 :=
  checked_range _ 34656 32 (by decide +kernel)
private theorem maximumRange34688 : Checked (rawOK sweep capLookup) 34688 34720 :=
  checked_range _ 34688 32 (by decide +kernel)
private theorem maximumRange34720 : Checked (rawOK sweep capLookup) 34720 34752 :=
  checked_range _ 34720 32 (by decide +kernel)
private theorem maximumRange34752 : Checked (rawOK sweep capLookup) 34752 34784 :=
  checked_range _ 34752 32 (by decide +kernel)
private theorem maximumRange34784 : Checked (rawOK sweep capLookup) 34784 34816 :=
  checked_range _ 34784 32 (by decide +kernel)
theorem maximum33 : Checked (rawOK sweep capLookup) 33792 34816 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange33792 maximumRange33824) (Sweep.Checked.join maximumRange33856 maximumRange33888)) (Sweep.Checked.join (Sweep.Checked.join maximumRange33920 maximumRange33952) (Sweep.Checked.join maximumRange33984 maximumRange34016))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange34048 maximumRange34080) (Sweep.Checked.join maximumRange34112 maximumRange34144)) (Sweep.Checked.join (Sweep.Checked.join maximumRange34176 maximumRange34208) (Sweep.Checked.join maximumRange34240 maximumRange34272)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange34304 maximumRange34336) (Sweep.Checked.join maximumRange34368 maximumRange34400)) (Sweep.Checked.join (Sweep.Checked.join maximumRange34432 maximumRange34464) (Sweep.Checked.join maximumRange34496 maximumRange34528))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange34560 maximumRange34592) (Sweep.Checked.join maximumRange34624 maximumRange34656)) (Sweep.Checked.join (Sweep.Checked.join maximumRange34688 maximumRange34720) (Sweep.Checked.join maximumRange34752 maximumRange34784)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
