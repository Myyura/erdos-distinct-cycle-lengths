module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange9216 : Checked (rawOK sweep capLookup) 9216 9248 :=
  checked_range _ 9216 32 (by decide +kernel)
private theorem maximumRange9248 : Checked (rawOK sweep capLookup) 9248 9280 :=
  checked_range _ 9248 32 (by decide +kernel)
private theorem maximumRange9280 : Checked (rawOK sweep capLookup) 9280 9312 :=
  checked_range _ 9280 32 (by decide +kernel)
private theorem maximumRange9312 : Checked (rawOK sweep capLookup) 9312 9344 :=
  checked_range _ 9312 32 (by decide +kernel)
private theorem maximumRange9344 : Checked (rawOK sweep capLookup) 9344 9376 :=
  checked_range _ 9344 32 (by decide +kernel)
private theorem maximumRange9376 : Checked (rawOK sweep capLookup) 9376 9408 :=
  checked_range _ 9376 32 (by decide +kernel)
private theorem maximumRange9408 : Checked (rawOK sweep capLookup) 9408 9440 :=
  checked_range _ 9408 32 (by decide +kernel)
private theorem maximumRange9440 : Checked (rawOK sweep capLookup) 9440 9472 :=
  checked_range _ 9440 32 (by decide +kernel)
private theorem maximumRange9472 : Checked (rawOK sweep capLookup) 9472 9504 :=
  checked_range _ 9472 32 (by decide +kernel)
private theorem maximumRange9504 : Checked (rawOK sweep capLookup) 9504 9536 :=
  checked_range _ 9504 32 (by decide +kernel)
private theorem maximumRange9536 : Checked (rawOK sweep capLookup) 9536 9568 :=
  checked_range _ 9536 32 (by decide +kernel)
private theorem maximumRange9568 : Checked (rawOK sweep capLookup) 9568 9600 :=
  checked_range _ 9568 32 (by decide +kernel)
private theorem maximumRange9600 : Checked (rawOK sweep capLookup) 9600 9632 :=
  checked_range _ 9600 32 (by decide +kernel)
private theorem maximumRange9632 : Checked (rawOK sweep capLookup) 9632 9664 :=
  checked_range _ 9632 32 (by decide +kernel)
private theorem maximumRange9664 : Checked (rawOK sweep capLookup) 9664 9696 :=
  checked_range _ 9664 32 (by decide +kernel)
private theorem maximumRange9696 : Checked (rawOK sweep capLookup) 9696 9728 :=
  checked_range _ 9696 32 (by decide +kernel)
private theorem maximumRange9728 : Checked (rawOK sweep capLookup) 9728 9760 :=
  checked_range _ 9728 32 (by decide +kernel)
private theorem maximumRange9760 : Checked (rawOK sweep capLookup) 9760 9792 :=
  checked_range _ 9760 32 (by decide +kernel)
private theorem maximumRange9792 : Checked (rawOK sweep capLookup) 9792 9824 :=
  checked_range _ 9792 32 (by decide +kernel)
private theorem maximumRange9824 : Checked (rawOK sweep capLookup) 9824 9856 :=
  checked_range _ 9824 32 (by decide +kernel)
private theorem maximumRange9856 : Checked (rawOK sweep capLookup) 9856 9888 :=
  checked_range _ 9856 32 (by decide +kernel)
private theorem maximumRange9888 : Checked (rawOK sweep capLookup) 9888 9920 :=
  checked_range _ 9888 32 (by decide +kernel)
private theorem maximumRange9920 : Checked (rawOK sweep capLookup) 9920 9952 :=
  checked_range _ 9920 32 (by decide +kernel)
private theorem maximumRange9952 : Checked (rawOK sweep capLookup) 9952 9984 :=
  checked_range _ 9952 32 (by decide +kernel)
private theorem maximumRange9984 : Checked (rawOK sweep capLookup) 9984 10016 :=
  checked_range _ 9984 32 (by decide +kernel)
private theorem maximumRange10016 : Checked (rawOK sweep capLookup) 10016 10048 :=
  checked_range _ 10016 32 (by decide +kernel)
private theorem maximumRange10048 : Checked (rawOK sweep capLookup) 10048 10080 :=
  checked_range _ 10048 32 (by decide +kernel)
private theorem maximumRange10080 : Checked (rawOK sweep capLookup) 10080 10112 :=
  checked_range _ 10080 32 (by decide +kernel)
private theorem maximumRange10112 : Checked (rawOK sweep capLookup) 10112 10144 :=
  checked_range _ 10112 32 (by decide +kernel)
private theorem maximumRange10144 : Checked (rawOK sweep capLookup) 10144 10176 :=
  checked_range _ 10144 32 (by decide +kernel)
private theorem maximumRange10176 : Checked (rawOK sweep capLookup) 10176 10208 :=
  checked_range _ 10176 32 (by decide +kernel)
private theorem maximumRange10208 : Checked (rawOK sweep capLookup) 10208 10240 :=
  checked_range _ 10208 32 (by decide +kernel)
theorem maximum9 : Checked (rawOK sweep capLookup) 9216 10240 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange9216 maximumRange9248) (Sweep.Checked.join maximumRange9280 maximumRange9312)) (Sweep.Checked.join (Sweep.Checked.join maximumRange9344 maximumRange9376) (Sweep.Checked.join maximumRange9408 maximumRange9440))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange9472 maximumRange9504) (Sweep.Checked.join maximumRange9536 maximumRange9568)) (Sweep.Checked.join (Sweep.Checked.join maximumRange9600 maximumRange9632) (Sweep.Checked.join maximumRange9664 maximumRange9696)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange9728 maximumRange9760) (Sweep.Checked.join maximumRange9792 maximumRange9824)) (Sweep.Checked.join (Sweep.Checked.join maximumRange9856 maximumRange9888) (Sweep.Checked.join maximumRange9920 maximumRange9952))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange9984 maximumRange10016) (Sweep.Checked.join maximumRange10048 maximumRange10080)) (Sweep.Checked.join (Sweep.Checked.join maximumRange10112 maximumRange10144) (Sweep.Checked.join maximumRange10176 maximumRange10208)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
