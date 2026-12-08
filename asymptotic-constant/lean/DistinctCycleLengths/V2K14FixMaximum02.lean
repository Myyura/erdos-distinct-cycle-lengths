module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange2048 : Checked (rawOK sweep capLookup) 2048 2080 :=
  checked_range _ 2048 32 (by decide +kernel)
private theorem maximumRange2080 : Checked (rawOK sweep capLookup) 2080 2112 :=
  checked_range _ 2080 32 (by decide +kernel)
private theorem maximumRange2112 : Checked (rawOK sweep capLookup) 2112 2144 :=
  checked_range _ 2112 32 (by decide +kernel)
private theorem maximumRange2144 : Checked (rawOK sweep capLookup) 2144 2176 :=
  checked_range _ 2144 32 (by decide +kernel)
private theorem maximumRange2176 : Checked (rawOK sweep capLookup) 2176 2208 :=
  checked_range _ 2176 32 (by decide +kernel)
private theorem maximumRange2208 : Checked (rawOK sweep capLookup) 2208 2240 :=
  checked_range _ 2208 32 (by decide +kernel)
private theorem maximumRange2240 : Checked (rawOK sweep capLookup) 2240 2272 :=
  checked_range _ 2240 32 (by decide +kernel)
private theorem maximumRange2272 : Checked (rawOK sweep capLookup) 2272 2304 :=
  checked_range _ 2272 32 (by decide +kernel)
private theorem maximumRange2304 : Checked (rawOK sweep capLookup) 2304 2336 :=
  checked_range _ 2304 32 (by decide +kernel)
private theorem maximumRange2336 : Checked (rawOK sweep capLookup) 2336 2368 :=
  checked_range _ 2336 32 (by decide +kernel)
private theorem maximumRange2368 : Checked (rawOK sweep capLookup) 2368 2400 :=
  checked_range _ 2368 32 (by decide +kernel)
private theorem maximumRange2400 : Checked (rawOK sweep capLookup) 2400 2432 :=
  checked_range _ 2400 32 (by decide +kernel)
private theorem maximumRange2432 : Checked (rawOK sweep capLookup) 2432 2464 :=
  checked_range _ 2432 32 (by decide +kernel)
private theorem maximumRange2464 : Checked (rawOK sweep capLookup) 2464 2496 :=
  checked_range _ 2464 32 (by decide +kernel)
private theorem maximumRange2496 : Checked (rawOK sweep capLookup) 2496 2528 :=
  checked_range _ 2496 32 (by decide +kernel)
private theorem maximumRange2528 : Checked (rawOK sweep capLookup) 2528 2560 :=
  checked_range _ 2528 32 (by decide +kernel)
private theorem maximumRange2560 : Checked (rawOK sweep capLookup) 2560 2592 :=
  checked_range _ 2560 32 (by decide +kernel)
private theorem maximumRange2592 : Checked (rawOK sweep capLookup) 2592 2624 :=
  checked_range _ 2592 32 (by decide +kernel)
private theorem maximumRange2624 : Checked (rawOK sweep capLookup) 2624 2656 :=
  checked_range _ 2624 32 (by decide +kernel)
private theorem maximumRange2656 : Checked (rawOK sweep capLookup) 2656 2688 :=
  checked_range _ 2656 32 (by decide +kernel)
private theorem maximumRange2688 : Checked (rawOK sweep capLookup) 2688 2720 :=
  checked_range _ 2688 32 (by decide +kernel)
private theorem maximumRange2720 : Checked (rawOK sweep capLookup) 2720 2752 :=
  checked_range _ 2720 32 (by decide +kernel)
private theorem maximumRange2752 : Checked (rawOK sweep capLookup) 2752 2784 :=
  checked_range _ 2752 32 (by decide +kernel)
private theorem maximumRange2784 : Checked (rawOK sweep capLookup) 2784 2816 :=
  checked_range _ 2784 32 (by decide +kernel)
private theorem maximumRange2816 : Checked (rawOK sweep capLookup) 2816 2848 :=
  checked_range _ 2816 32 (by decide +kernel)
private theorem maximumRange2848 : Checked (rawOK sweep capLookup) 2848 2880 :=
  checked_range _ 2848 32 (by decide +kernel)
private theorem maximumRange2880 : Checked (rawOK sweep capLookup) 2880 2912 :=
  checked_range _ 2880 32 (by decide +kernel)
private theorem maximumRange2912 : Checked (rawOK sweep capLookup) 2912 2944 :=
  checked_range _ 2912 32 (by decide +kernel)
private theorem maximumRange2944 : Checked (rawOK sweep capLookup) 2944 2976 :=
  checked_range _ 2944 32 (by decide +kernel)
private theorem maximumRange2976 : Checked (rawOK sweep capLookup) 2976 3008 :=
  checked_range _ 2976 32 (by decide +kernel)
private theorem maximumRange3008 : Checked (rawOK sweep capLookup) 3008 3040 :=
  checked_range _ 3008 32 (by decide +kernel)
private theorem maximumRange3040 : Checked (rawOK sweep capLookup) 3040 3072 :=
  checked_range _ 3040 32 (by decide +kernel)
theorem maximum2 : Checked (rawOK sweep capLookup) 2048 3072 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange2048 maximumRange2080) (Sweep.Checked.join maximumRange2112 maximumRange2144)) (Sweep.Checked.join (Sweep.Checked.join maximumRange2176 maximumRange2208) (Sweep.Checked.join maximumRange2240 maximumRange2272))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange2304 maximumRange2336) (Sweep.Checked.join maximumRange2368 maximumRange2400)) (Sweep.Checked.join (Sweep.Checked.join maximumRange2432 maximumRange2464) (Sweep.Checked.join maximumRange2496 maximumRange2528)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange2560 maximumRange2592) (Sweep.Checked.join maximumRange2624 maximumRange2656)) (Sweep.Checked.join (Sweep.Checked.join maximumRange2688 maximumRange2720) (Sweep.Checked.join maximumRange2752 maximumRange2784))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange2816 maximumRange2848) (Sweep.Checked.join maximumRange2880 maximumRange2912)) (Sweep.Checked.join (Sweep.Checked.join maximumRange2944 maximumRange2976) (Sweep.Checked.join maximumRange3008 maximumRange3040)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
