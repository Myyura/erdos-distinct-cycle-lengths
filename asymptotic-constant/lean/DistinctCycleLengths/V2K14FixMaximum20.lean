module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange20480 : Checked (rawOK sweep capLookup) 20480 20512 :=
  checked_range _ 20480 32 (by decide +kernel)
private theorem maximumRange20512 : Checked (rawOK sweep capLookup) 20512 20544 :=
  checked_range _ 20512 32 (by decide +kernel)
private theorem maximumRange20544 : Checked (rawOK sweep capLookup) 20544 20576 :=
  checked_range _ 20544 32 (by decide +kernel)
private theorem maximumRange20576 : Checked (rawOK sweep capLookup) 20576 20608 :=
  checked_range _ 20576 32 (by decide +kernel)
private theorem maximumRange20608 : Checked (rawOK sweep capLookup) 20608 20640 :=
  checked_range _ 20608 32 (by decide +kernel)
private theorem maximumRange20640 : Checked (rawOK sweep capLookup) 20640 20672 :=
  checked_range _ 20640 32 (by decide +kernel)
private theorem maximumRange20672 : Checked (rawOK sweep capLookup) 20672 20704 :=
  checked_range _ 20672 32 (by decide +kernel)
private theorem maximumRange20704 : Checked (rawOK sweep capLookup) 20704 20736 :=
  checked_range _ 20704 32 (by decide +kernel)
private theorem maximumRange20736 : Checked (rawOK sweep capLookup) 20736 20768 :=
  checked_range _ 20736 32 (by decide +kernel)
private theorem maximumRange20768 : Checked (rawOK sweep capLookup) 20768 20800 :=
  checked_range _ 20768 32 (by decide +kernel)
private theorem maximumRange20800 : Checked (rawOK sweep capLookup) 20800 20832 :=
  checked_range _ 20800 32 (by decide +kernel)
private theorem maximumRange20832 : Checked (rawOK sweep capLookup) 20832 20864 :=
  checked_range _ 20832 32 (by decide +kernel)
private theorem maximumRange20864 : Checked (rawOK sweep capLookup) 20864 20896 :=
  checked_range _ 20864 32 (by decide +kernel)
private theorem maximumRange20896 : Checked (rawOK sweep capLookup) 20896 20928 :=
  checked_range _ 20896 32 (by decide +kernel)
private theorem maximumRange20928 : Checked (rawOK sweep capLookup) 20928 20960 :=
  checked_range _ 20928 32 (by decide +kernel)
private theorem maximumRange20960 : Checked (rawOK sweep capLookup) 20960 20992 :=
  checked_range _ 20960 32 (by decide +kernel)
private theorem maximumRange20992 : Checked (rawOK sweep capLookup) 20992 21024 :=
  checked_range _ 20992 32 (by decide +kernel)
private theorem maximumRange21024 : Checked (rawOK sweep capLookup) 21024 21056 :=
  checked_range _ 21024 32 (by decide +kernel)
private theorem maximumRange21056 : Checked (rawOK sweep capLookup) 21056 21088 :=
  checked_range _ 21056 32 (by decide +kernel)
private theorem maximumRange21088 : Checked (rawOK sweep capLookup) 21088 21120 :=
  checked_range _ 21088 32 (by decide +kernel)
private theorem maximumRange21120 : Checked (rawOK sweep capLookup) 21120 21152 :=
  checked_range _ 21120 32 (by decide +kernel)
private theorem maximumRange21152 : Checked (rawOK sweep capLookup) 21152 21184 :=
  checked_range _ 21152 32 (by decide +kernel)
private theorem maximumRange21184 : Checked (rawOK sweep capLookup) 21184 21216 :=
  checked_range _ 21184 32 (by decide +kernel)
private theorem maximumRange21216 : Checked (rawOK sweep capLookup) 21216 21248 :=
  checked_range _ 21216 32 (by decide +kernel)
private theorem maximumRange21248 : Checked (rawOK sweep capLookup) 21248 21280 :=
  checked_range _ 21248 32 (by decide +kernel)
private theorem maximumRange21280 : Checked (rawOK sweep capLookup) 21280 21312 :=
  checked_range _ 21280 32 (by decide +kernel)
private theorem maximumRange21312 : Checked (rawOK sweep capLookup) 21312 21344 :=
  checked_range _ 21312 32 (by decide +kernel)
private theorem maximumRange21344 : Checked (rawOK sweep capLookup) 21344 21376 :=
  checked_range _ 21344 32 (by decide +kernel)
private theorem maximumRange21376 : Checked (rawOK sweep capLookup) 21376 21408 :=
  checked_range _ 21376 32 (by decide +kernel)
private theorem maximumRange21408 : Checked (rawOK sweep capLookup) 21408 21440 :=
  checked_range _ 21408 32 (by decide +kernel)
private theorem maximumRange21440 : Checked (rawOK sweep capLookup) 21440 21472 :=
  checked_range _ 21440 32 (by decide +kernel)
private theorem maximumRange21472 : Checked (rawOK sweep capLookup) 21472 21504 :=
  checked_range _ 21472 32 (by decide +kernel)
theorem maximum20 : Checked (rawOK sweep capLookup) 20480 21504 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange20480 maximumRange20512) (Sweep.Checked.join maximumRange20544 maximumRange20576)) (Sweep.Checked.join (Sweep.Checked.join maximumRange20608 maximumRange20640) (Sweep.Checked.join maximumRange20672 maximumRange20704))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange20736 maximumRange20768) (Sweep.Checked.join maximumRange20800 maximumRange20832)) (Sweep.Checked.join (Sweep.Checked.join maximumRange20864 maximumRange20896) (Sweep.Checked.join maximumRange20928 maximumRange20960)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange20992 maximumRange21024) (Sweep.Checked.join maximumRange21056 maximumRange21088)) (Sweep.Checked.join (Sweep.Checked.join maximumRange21120 maximumRange21152) (Sweep.Checked.join maximumRange21184 maximumRange21216))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange21248 maximumRange21280) (Sweep.Checked.join maximumRange21312 maximumRange21344)) (Sweep.Checked.join (Sweep.Checked.join maximumRange21376 maximumRange21408) (Sweep.Checked.join maximumRange21440 maximumRange21472)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
