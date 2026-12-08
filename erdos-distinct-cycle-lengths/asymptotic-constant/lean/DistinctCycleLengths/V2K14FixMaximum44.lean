module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange45056 : Checked (rawOK sweep capLookup) 45056 45088 :=
  checked_range _ 45056 32 (by decide +kernel)
private theorem maximumRange45088 : Checked (rawOK sweep capLookup) 45088 45120 :=
  checked_range _ 45088 32 (by decide +kernel)
private theorem maximumRange45120 : Checked (rawOK sweep capLookup) 45120 45152 :=
  checked_range _ 45120 32 (by decide +kernel)
private theorem maximumRange45152 : Checked (rawOK sweep capLookup) 45152 45184 :=
  checked_range _ 45152 32 (by decide +kernel)
private theorem maximumRange45184 : Checked (rawOK sweep capLookup) 45184 45216 :=
  checked_range _ 45184 32 (by decide +kernel)
private theorem maximumRange45216 : Checked (rawOK sweep capLookup) 45216 45248 :=
  checked_range _ 45216 32 (by decide +kernel)
private theorem maximumRange45248 : Checked (rawOK sweep capLookup) 45248 45280 :=
  checked_range _ 45248 32 (by decide +kernel)
private theorem maximumRange45280 : Checked (rawOK sweep capLookup) 45280 45312 :=
  checked_range _ 45280 32 (by decide +kernel)
private theorem maximumRange45312 : Checked (rawOK sweep capLookup) 45312 45344 :=
  checked_range _ 45312 32 (by decide +kernel)
private theorem maximumRange45344 : Checked (rawOK sweep capLookup) 45344 45376 :=
  checked_range _ 45344 32 (by decide +kernel)
private theorem maximumRange45376 : Checked (rawOK sweep capLookup) 45376 45408 :=
  checked_range _ 45376 32 (by decide +kernel)
private theorem maximumRange45408 : Checked (rawOK sweep capLookup) 45408 45440 :=
  checked_range _ 45408 32 (by decide +kernel)
private theorem maximumRange45440 : Checked (rawOK sweep capLookup) 45440 45472 :=
  checked_range _ 45440 32 (by decide +kernel)
private theorem maximumRange45472 : Checked (rawOK sweep capLookup) 45472 45504 :=
  checked_range _ 45472 32 (by decide +kernel)
private theorem maximumRange45504 : Checked (rawOK sweep capLookup) 45504 45536 :=
  checked_range _ 45504 32 (by decide +kernel)
private theorem maximumRange45536 : Checked (rawOK sweep capLookup) 45536 45568 :=
  checked_range _ 45536 32 (by decide +kernel)
private theorem maximumRange45568 : Checked (rawOK sweep capLookup) 45568 45600 :=
  checked_range _ 45568 32 (by decide +kernel)
private theorem maximumRange45600 : Checked (rawOK sweep capLookup) 45600 45632 :=
  checked_range _ 45600 32 (by decide +kernel)
private theorem maximumRange45632 : Checked (rawOK sweep capLookup) 45632 45664 :=
  checked_range _ 45632 32 (by decide +kernel)
private theorem maximumRange45664 : Checked (rawOK sweep capLookup) 45664 45696 :=
  checked_range _ 45664 32 (by decide +kernel)
private theorem maximumRange45696 : Checked (rawOK sweep capLookup) 45696 45728 :=
  checked_range _ 45696 32 (by decide +kernel)
private theorem maximumRange45728 : Checked (rawOK sweep capLookup) 45728 45760 :=
  checked_range _ 45728 32 (by decide +kernel)
private theorem maximumRange45760 : Checked (rawOK sweep capLookup) 45760 45792 :=
  checked_range _ 45760 32 (by decide +kernel)
private theorem maximumRange45792 : Checked (rawOK sweep capLookup) 45792 45824 :=
  checked_range _ 45792 32 (by decide +kernel)
private theorem maximumRange45824 : Checked (rawOK sweep capLookup) 45824 45856 :=
  checked_range _ 45824 32 (by decide +kernel)
private theorem maximumRange45856 : Checked (rawOK sweep capLookup) 45856 45888 :=
  checked_range _ 45856 32 (by decide +kernel)
private theorem maximumRange45888 : Checked (rawOK sweep capLookup) 45888 45920 :=
  checked_range _ 45888 32 (by decide +kernel)
private theorem maximumRange45920 : Checked (rawOK sweep capLookup) 45920 45952 :=
  checked_range _ 45920 32 (by decide +kernel)
private theorem maximumRange45952 : Checked (rawOK sweep capLookup) 45952 45984 :=
  checked_range _ 45952 32 (by decide +kernel)
private theorem maximumRange45984 : Checked (rawOK sweep capLookup) 45984 46016 :=
  checked_range _ 45984 32 (by decide +kernel)
private theorem maximumRange46016 : Checked (rawOK sweep capLookup) 46016 46048 :=
  checked_range _ 46016 32 (by decide +kernel)
private theorem maximumRange46048 : Checked (rawOK sweep capLookup) 46048 46080 :=
  checked_range _ 46048 32 (by decide +kernel)
theorem maximum44 : Checked (rawOK sweep capLookup) 45056 46080 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange45056 maximumRange45088) (Sweep.Checked.join maximumRange45120 maximumRange45152)) (Sweep.Checked.join (Sweep.Checked.join maximumRange45184 maximumRange45216) (Sweep.Checked.join maximumRange45248 maximumRange45280))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange45312 maximumRange45344) (Sweep.Checked.join maximumRange45376 maximumRange45408)) (Sweep.Checked.join (Sweep.Checked.join maximumRange45440 maximumRange45472) (Sweep.Checked.join maximumRange45504 maximumRange45536)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange45568 maximumRange45600) (Sweep.Checked.join maximumRange45632 maximumRange45664)) (Sweep.Checked.join (Sweep.Checked.join maximumRange45696 maximumRange45728) (Sweep.Checked.join maximumRange45760 maximumRange45792))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange45824 maximumRange45856) (Sweep.Checked.join maximumRange45888 maximumRange45920)) (Sweep.Checked.join (Sweep.Checked.join maximumRange45952 maximumRange45984) (Sweep.Checked.join maximumRange46016 maximumRange46048)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
