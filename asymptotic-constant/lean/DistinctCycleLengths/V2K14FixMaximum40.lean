module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange40960 : Checked (rawOK sweep capLookup) 40960 40992 :=
  checked_range _ 40960 32 (by decide +kernel)
private theorem maximumRange40992 : Checked (rawOK sweep capLookup) 40992 41024 :=
  checked_range _ 40992 32 (by decide +kernel)
private theorem maximumRange41024 : Checked (rawOK sweep capLookup) 41024 41056 :=
  checked_range _ 41024 32 (by decide +kernel)
private theorem maximumRange41056 : Checked (rawOK sweep capLookup) 41056 41088 :=
  checked_range _ 41056 32 (by decide +kernel)
private theorem maximumRange41088 : Checked (rawOK sweep capLookup) 41088 41120 :=
  checked_range _ 41088 32 (by decide +kernel)
private theorem maximumRange41120 : Checked (rawOK sweep capLookup) 41120 41152 :=
  checked_range _ 41120 32 (by decide +kernel)
private theorem maximumRange41152 : Checked (rawOK sweep capLookup) 41152 41184 :=
  checked_range _ 41152 32 (by decide +kernel)
private theorem maximumRange41184 : Checked (rawOK sweep capLookup) 41184 41216 :=
  checked_range _ 41184 32 (by decide +kernel)
private theorem maximumRange41216 : Checked (rawOK sweep capLookup) 41216 41248 :=
  checked_range _ 41216 32 (by decide +kernel)
private theorem maximumRange41248 : Checked (rawOK sweep capLookup) 41248 41280 :=
  checked_range _ 41248 32 (by decide +kernel)
private theorem maximumRange41280 : Checked (rawOK sweep capLookup) 41280 41312 :=
  checked_range _ 41280 32 (by decide +kernel)
private theorem maximumRange41312 : Checked (rawOK sweep capLookup) 41312 41344 :=
  checked_range _ 41312 32 (by decide +kernel)
private theorem maximumRange41344 : Checked (rawOK sweep capLookup) 41344 41376 :=
  checked_range _ 41344 32 (by decide +kernel)
private theorem maximumRange41376 : Checked (rawOK sweep capLookup) 41376 41408 :=
  checked_range _ 41376 32 (by decide +kernel)
private theorem maximumRange41408 : Checked (rawOK sweep capLookup) 41408 41440 :=
  checked_range _ 41408 32 (by decide +kernel)
private theorem maximumRange41440 : Checked (rawOK sweep capLookup) 41440 41472 :=
  checked_range _ 41440 32 (by decide +kernel)
private theorem maximumRange41472 : Checked (rawOK sweep capLookup) 41472 41504 :=
  checked_range _ 41472 32 (by decide +kernel)
private theorem maximumRange41504 : Checked (rawOK sweep capLookup) 41504 41536 :=
  checked_range _ 41504 32 (by decide +kernel)
private theorem maximumRange41536 : Checked (rawOK sweep capLookup) 41536 41568 :=
  checked_range _ 41536 32 (by decide +kernel)
private theorem maximumRange41568 : Checked (rawOK sweep capLookup) 41568 41600 :=
  checked_range _ 41568 32 (by decide +kernel)
private theorem maximumRange41600 : Checked (rawOK sweep capLookup) 41600 41632 :=
  checked_range _ 41600 32 (by decide +kernel)
private theorem maximumRange41632 : Checked (rawOK sweep capLookup) 41632 41664 :=
  checked_range _ 41632 32 (by decide +kernel)
private theorem maximumRange41664 : Checked (rawOK sweep capLookup) 41664 41696 :=
  checked_range _ 41664 32 (by decide +kernel)
private theorem maximumRange41696 : Checked (rawOK sweep capLookup) 41696 41728 :=
  checked_range _ 41696 32 (by decide +kernel)
private theorem maximumRange41728 : Checked (rawOK sweep capLookup) 41728 41760 :=
  checked_range _ 41728 32 (by decide +kernel)
private theorem maximumRange41760 : Checked (rawOK sweep capLookup) 41760 41792 :=
  checked_range _ 41760 32 (by decide +kernel)
private theorem maximumRange41792 : Checked (rawOK sweep capLookup) 41792 41824 :=
  checked_range _ 41792 32 (by decide +kernel)
private theorem maximumRange41824 : Checked (rawOK sweep capLookup) 41824 41856 :=
  checked_range _ 41824 32 (by decide +kernel)
private theorem maximumRange41856 : Checked (rawOK sweep capLookup) 41856 41888 :=
  checked_range _ 41856 32 (by decide +kernel)
private theorem maximumRange41888 : Checked (rawOK sweep capLookup) 41888 41920 :=
  checked_range _ 41888 32 (by decide +kernel)
private theorem maximumRange41920 : Checked (rawOK sweep capLookup) 41920 41952 :=
  checked_range _ 41920 32 (by decide +kernel)
private theorem maximumRange41952 : Checked (rawOK sweep capLookup) 41952 41984 :=
  checked_range _ 41952 32 (by decide +kernel)
theorem maximum40 : Checked (rawOK sweep capLookup) 40960 41984 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange40960 maximumRange40992) (Sweep.Checked.join maximumRange41024 maximumRange41056)) (Sweep.Checked.join (Sweep.Checked.join maximumRange41088 maximumRange41120) (Sweep.Checked.join maximumRange41152 maximumRange41184))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange41216 maximumRange41248) (Sweep.Checked.join maximumRange41280 maximumRange41312)) (Sweep.Checked.join (Sweep.Checked.join maximumRange41344 maximumRange41376) (Sweep.Checked.join maximumRange41408 maximumRange41440)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange41472 maximumRange41504) (Sweep.Checked.join maximumRange41536 maximumRange41568)) (Sweep.Checked.join (Sweep.Checked.join maximumRange41600 maximumRange41632) (Sweep.Checked.join maximumRange41664 maximumRange41696))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange41728 maximumRange41760) (Sweep.Checked.join maximumRange41792 maximumRange41824)) (Sweep.Checked.join (Sweep.Checked.join maximumRange41856 maximumRange41888) (Sweep.Checked.join maximumRange41920 maximumRange41952)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
