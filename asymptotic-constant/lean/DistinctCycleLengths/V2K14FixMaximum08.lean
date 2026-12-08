module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange8192 : Checked (rawOK sweep capLookup) 8192 8224 :=
  checked_range _ 8192 32 (by decide +kernel)
private theorem maximumRange8224 : Checked (rawOK sweep capLookup) 8224 8256 :=
  checked_range _ 8224 32 (by decide +kernel)
private theorem maximumRange8256 : Checked (rawOK sweep capLookup) 8256 8288 :=
  checked_range _ 8256 32 (by decide +kernel)
private theorem maximumRange8288 : Checked (rawOK sweep capLookup) 8288 8320 :=
  checked_range _ 8288 32 (by decide +kernel)
private theorem maximumRange8320 : Checked (rawOK sweep capLookup) 8320 8352 :=
  checked_range _ 8320 32 (by decide +kernel)
private theorem maximumRange8352 : Checked (rawOK sweep capLookup) 8352 8384 :=
  checked_range _ 8352 32 (by decide +kernel)
private theorem maximumRange8384 : Checked (rawOK sweep capLookup) 8384 8416 :=
  checked_range _ 8384 32 (by decide +kernel)
private theorem maximumRange8416 : Checked (rawOK sweep capLookup) 8416 8448 :=
  checked_range _ 8416 32 (by decide +kernel)
private theorem maximumRange8448 : Checked (rawOK sweep capLookup) 8448 8480 :=
  checked_range _ 8448 32 (by decide +kernel)
private theorem maximumRange8480 : Checked (rawOK sweep capLookup) 8480 8512 :=
  checked_range _ 8480 32 (by decide +kernel)
private theorem maximumRange8512 : Checked (rawOK sweep capLookup) 8512 8544 :=
  checked_range _ 8512 32 (by decide +kernel)
private theorem maximumRange8544 : Checked (rawOK sweep capLookup) 8544 8576 :=
  checked_range _ 8544 32 (by decide +kernel)
private theorem maximumRange8576 : Checked (rawOK sweep capLookup) 8576 8608 :=
  checked_range _ 8576 32 (by decide +kernel)
private theorem maximumRange8608 : Checked (rawOK sweep capLookup) 8608 8640 :=
  checked_range _ 8608 32 (by decide +kernel)
private theorem maximumRange8640 : Checked (rawOK sweep capLookup) 8640 8672 :=
  checked_range _ 8640 32 (by decide +kernel)
private theorem maximumRange8672 : Checked (rawOK sweep capLookup) 8672 8704 :=
  checked_range _ 8672 32 (by decide +kernel)
private theorem maximumRange8704 : Checked (rawOK sweep capLookup) 8704 8736 :=
  checked_range _ 8704 32 (by decide +kernel)
private theorem maximumRange8736 : Checked (rawOK sweep capLookup) 8736 8768 :=
  checked_range _ 8736 32 (by decide +kernel)
private theorem maximumRange8768 : Checked (rawOK sweep capLookup) 8768 8800 :=
  checked_range _ 8768 32 (by decide +kernel)
private theorem maximumRange8800 : Checked (rawOK sweep capLookup) 8800 8832 :=
  checked_range _ 8800 32 (by decide +kernel)
private theorem maximumRange8832 : Checked (rawOK sweep capLookup) 8832 8864 :=
  checked_range _ 8832 32 (by decide +kernel)
private theorem maximumRange8864 : Checked (rawOK sweep capLookup) 8864 8896 :=
  checked_range _ 8864 32 (by decide +kernel)
private theorem maximumRange8896 : Checked (rawOK sweep capLookup) 8896 8928 :=
  checked_range _ 8896 32 (by decide +kernel)
private theorem maximumRange8928 : Checked (rawOK sweep capLookup) 8928 8960 :=
  checked_range _ 8928 32 (by decide +kernel)
private theorem maximumRange8960 : Checked (rawOK sweep capLookup) 8960 8992 :=
  checked_range _ 8960 32 (by decide +kernel)
private theorem maximumRange8992 : Checked (rawOK sweep capLookup) 8992 9024 :=
  checked_range _ 8992 32 (by decide +kernel)
private theorem maximumRange9024 : Checked (rawOK sweep capLookup) 9024 9056 :=
  checked_range _ 9024 32 (by decide +kernel)
private theorem maximumRange9056 : Checked (rawOK sweep capLookup) 9056 9088 :=
  checked_range _ 9056 32 (by decide +kernel)
private theorem maximumRange9088 : Checked (rawOK sweep capLookup) 9088 9120 :=
  checked_range _ 9088 32 (by decide +kernel)
private theorem maximumRange9120 : Checked (rawOK sweep capLookup) 9120 9152 :=
  checked_range _ 9120 32 (by decide +kernel)
private theorem maximumRange9152 : Checked (rawOK sweep capLookup) 9152 9184 :=
  checked_range _ 9152 32 (by decide +kernel)
private theorem maximumRange9184 : Checked (rawOK sweep capLookup) 9184 9216 :=
  checked_range _ 9184 32 (by decide +kernel)
theorem maximum8 : Checked (rawOK sweep capLookup) 8192 9216 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange8192 maximumRange8224) (Sweep.Checked.join maximumRange8256 maximumRange8288)) (Sweep.Checked.join (Sweep.Checked.join maximumRange8320 maximumRange8352) (Sweep.Checked.join maximumRange8384 maximumRange8416))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange8448 maximumRange8480) (Sweep.Checked.join maximumRange8512 maximumRange8544)) (Sweep.Checked.join (Sweep.Checked.join maximumRange8576 maximumRange8608) (Sweep.Checked.join maximumRange8640 maximumRange8672)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange8704 maximumRange8736) (Sweep.Checked.join maximumRange8768 maximumRange8800)) (Sweep.Checked.join (Sweep.Checked.join maximumRange8832 maximumRange8864) (Sweep.Checked.join maximumRange8896 maximumRange8928))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange8960 maximumRange8992) (Sweep.Checked.join maximumRange9024 maximumRange9056)) (Sweep.Checked.join (Sweep.Checked.join maximumRange9088 maximumRange9120) (Sweep.Checked.join maximumRange9152 maximumRange9184)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
