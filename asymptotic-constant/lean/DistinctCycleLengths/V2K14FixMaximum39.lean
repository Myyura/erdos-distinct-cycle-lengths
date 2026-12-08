module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange39936 : Checked (rawOK sweep capLookup) 39936 39968 :=
  checked_range _ 39936 32 (by decide +kernel)
private theorem maximumRange39968 : Checked (rawOK sweep capLookup) 39968 40000 :=
  checked_range _ 39968 32 (by decide +kernel)
private theorem maximumRange40000 : Checked (rawOK sweep capLookup) 40000 40032 :=
  checked_range _ 40000 32 (by decide +kernel)
private theorem maximumRange40032 : Checked (rawOK sweep capLookup) 40032 40064 :=
  checked_range _ 40032 32 (by decide +kernel)
private theorem maximumRange40064 : Checked (rawOK sweep capLookup) 40064 40096 :=
  checked_range _ 40064 32 (by decide +kernel)
private theorem maximumRange40096 : Checked (rawOK sweep capLookup) 40096 40128 :=
  checked_range _ 40096 32 (by decide +kernel)
private theorem maximumRange40128 : Checked (rawOK sweep capLookup) 40128 40160 :=
  checked_range _ 40128 32 (by decide +kernel)
private theorem maximumRange40160 : Checked (rawOK sweep capLookup) 40160 40192 :=
  checked_range _ 40160 32 (by decide +kernel)
private theorem maximumRange40192 : Checked (rawOK sweep capLookup) 40192 40224 :=
  checked_range _ 40192 32 (by decide +kernel)
private theorem maximumRange40224 : Checked (rawOK sweep capLookup) 40224 40256 :=
  checked_range _ 40224 32 (by decide +kernel)
private theorem maximumRange40256 : Checked (rawOK sweep capLookup) 40256 40288 :=
  checked_range _ 40256 32 (by decide +kernel)
private theorem maximumRange40288 : Checked (rawOK sweep capLookup) 40288 40320 :=
  checked_range _ 40288 32 (by decide +kernel)
private theorem maximumRange40320 : Checked (rawOK sweep capLookup) 40320 40352 :=
  checked_range _ 40320 32 (by decide +kernel)
private theorem maximumRange40352 : Checked (rawOK sweep capLookup) 40352 40384 :=
  checked_range _ 40352 32 (by decide +kernel)
private theorem maximumRange40384 : Checked (rawOK sweep capLookup) 40384 40416 :=
  checked_range _ 40384 32 (by decide +kernel)
private theorem maximumRange40416 : Checked (rawOK sweep capLookup) 40416 40448 :=
  checked_range _ 40416 32 (by decide +kernel)
private theorem maximumRange40448 : Checked (rawOK sweep capLookup) 40448 40480 :=
  checked_range _ 40448 32 (by decide +kernel)
private theorem maximumRange40480 : Checked (rawOK sweep capLookup) 40480 40512 :=
  checked_range _ 40480 32 (by decide +kernel)
private theorem maximumRange40512 : Checked (rawOK sweep capLookup) 40512 40544 :=
  checked_range _ 40512 32 (by decide +kernel)
private theorem maximumRange40544 : Checked (rawOK sweep capLookup) 40544 40576 :=
  checked_range _ 40544 32 (by decide +kernel)
private theorem maximumRange40576 : Checked (rawOK sweep capLookup) 40576 40608 :=
  checked_range _ 40576 32 (by decide +kernel)
private theorem maximumRange40608 : Checked (rawOK sweep capLookup) 40608 40640 :=
  checked_range _ 40608 32 (by decide +kernel)
private theorem maximumRange40640 : Checked (rawOK sweep capLookup) 40640 40672 :=
  checked_range _ 40640 32 (by decide +kernel)
private theorem maximumRange40672 : Checked (rawOK sweep capLookup) 40672 40704 :=
  checked_range _ 40672 32 (by decide +kernel)
private theorem maximumRange40704 : Checked (rawOK sweep capLookup) 40704 40736 :=
  checked_range _ 40704 32 (by decide +kernel)
private theorem maximumRange40736 : Checked (rawOK sweep capLookup) 40736 40768 :=
  checked_range _ 40736 32 (by decide +kernel)
private theorem maximumRange40768 : Checked (rawOK sweep capLookup) 40768 40800 :=
  checked_range _ 40768 32 (by decide +kernel)
private theorem maximumRange40800 : Checked (rawOK sweep capLookup) 40800 40832 :=
  checked_range _ 40800 32 (by decide +kernel)
private theorem maximumRange40832 : Checked (rawOK sweep capLookup) 40832 40864 :=
  checked_range _ 40832 32 (by decide +kernel)
private theorem maximumRange40864 : Checked (rawOK sweep capLookup) 40864 40896 :=
  checked_range _ 40864 32 (by decide +kernel)
private theorem maximumRange40896 : Checked (rawOK sweep capLookup) 40896 40928 :=
  checked_range _ 40896 32 (by decide +kernel)
private theorem maximumRange40928 : Checked (rawOK sweep capLookup) 40928 40960 :=
  checked_range _ 40928 32 (by decide +kernel)
theorem maximum39 : Checked (rawOK sweep capLookup) 39936 40960 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange39936 maximumRange39968) (Sweep.Checked.join maximumRange40000 maximumRange40032)) (Sweep.Checked.join (Sweep.Checked.join maximumRange40064 maximumRange40096) (Sweep.Checked.join maximumRange40128 maximumRange40160))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange40192 maximumRange40224) (Sweep.Checked.join maximumRange40256 maximumRange40288)) (Sweep.Checked.join (Sweep.Checked.join maximumRange40320 maximumRange40352) (Sweep.Checked.join maximumRange40384 maximumRange40416)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange40448 maximumRange40480) (Sweep.Checked.join maximumRange40512 maximumRange40544)) (Sweep.Checked.join (Sweep.Checked.join maximumRange40576 maximumRange40608) (Sweep.Checked.join maximumRange40640 maximumRange40672))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange40704 maximumRange40736) (Sweep.Checked.join maximumRange40768 maximumRange40800)) (Sweep.Checked.join (Sweep.Checked.join maximumRange40832 maximumRange40864) (Sweep.Checked.join maximumRange40896 maximumRange40928)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
