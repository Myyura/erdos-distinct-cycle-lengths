module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange32768 : Checked (rawOK sweep capLookup) 32768 32800 :=
  checked_range _ 32768 32 (by decide +kernel)
private theorem maximumRange32800 : Checked (rawOK sweep capLookup) 32800 32832 :=
  checked_range _ 32800 32 (by decide +kernel)
private theorem maximumRange32832 : Checked (rawOK sweep capLookup) 32832 32864 :=
  checked_range _ 32832 32 (by decide +kernel)
private theorem maximumRange32864 : Checked (rawOK sweep capLookup) 32864 32896 :=
  checked_range _ 32864 32 (by decide +kernel)
private theorem maximumRange32896 : Checked (rawOK sweep capLookup) 32896 32928 :=
  checked_range _ 32896 32 (by decide +kernel)
private theorem maximumRange32928 : Checked (rawOK sweep capLookup) 32928 32960 :=
  checked_range _ 32928 32 (by decide +kernel)
private theorem maximumRange32960 : Checked (rawOK sweep capLookup) 32960 32992 :=
  checked_range _ 32960 32 (by decide +kernel)
private theorem maximumRange32992 : Checked (rawOK sweep capLookup) 32992 33024 :=
  checked_range _ 32992 32 (by decide +kernel)
private theorem maximumRange33024 : Checked (rawOK sweep capLookup) 33024 33056 :=
  checked_range _ 33024 32 (by decide +kernel)
private theorem maximumRange33056 : Checked (rawOK sweep capLookup) 33056 33088 :=
  checked_range _ 33056 32 (by decide +kernel)
private theorem maximumRange33088 : Checked (rawOK sweep capLookup) 33088 33120 :=
  checked_range _ 33088 32 (by decide +kernel)
private theorem maximumRange33120 : Checked (rawOK sweep capLookup) 33120 33152 :=
  checked_range _ 33120 32 (by decide +kernel)
private theorem maximumRange33152 : Checked (rawOK sweep capLookup) 33152 33184 :=
  checked_range _ 33152 32 (by decide +kernel)
private theorem maximumRange33184 : Checked (rawOK sweep capLookup) 33184 33216 :=
  checked_range _ 33184 32 (by decide +kernel)
private theorem maximumRange33216 : Checked (rawOK sweep capLookup) 33216 33248 :=
  checked_range _ 33216 32 (by decide +kernel)
private theorem maximumRange33248 : Checked (rawOK sweep capLookup) 33248 33280 :=
  checked_range _ 33248 32 (by decide +kernel)
private theorem maximumRange33280 : Checked (rawOK sweep capLookup) 33280 33312 :=
  checked_range _ 33280 32 (by decide +kernel)
private theorem maximumRange33312 : Checked (rawOK sweep capLookup) 33312 33344 :=
  checked_range _ 33312 32 (by decide +kernel)
private theorem maximumRange33344 : Checked (rawOK sweep capLookup) 33344 33376 :=
  checked_range _ 33344 32 (by decide +kernel)
private theorem maximumRange33376 : Checked (rawOK sweep capLookup) 33376 33408 :=
  checked_range _ 33376 32 (by decide +kernel)
private theorem maximumRange33408 : Checked (rawOK sweep capLookup) 33408 33440 :=
  checked_range _ 33408 32 (by decide +kernel)
private theorem maximumRange33440 : Checked (rawOK sweep capLookup) 33440 33472 :=
  checked_range _ 33440 32 (by decide +kernel)
private theorem maximumRange33472 : Checked (rawOK sweep capLookup) 33472 33504 :=
  checked_range _ 33472 32 (by decide +kernel)
private theorem maximumRange33504 : Checked (rawOK sweep capLookup) 33504 33536 :=
  checked_range _ 33504 32 (by decide +kernel)
private theorem maximumRange33536 : Checked (rawOK sweep capLookup) 33536 33568 :=
  checked_range _ 33536 32 (by decide +kernel)
private theorem maximumRange33568 : Checked (rawOK sweep capLookup) 33568 33600 :=
  checked_range _ 33568 32 (by decide +kernel)
private theorem maximumRange33600 : Checked (rawOK sweep capLookup) 33600 33632 :=
  checked_range _ 33600 32 (by decide +kernel)
private theorem maximumRange33632 : Checked (rawOK sweep capLookup) 33632 33664 :=
  checked_range _ 33632 32 (by decide +kernel)
private theorem maximumRange33664 : Checked (rawOK sweep capLookup) 33664 33696 :=
  checked_range _ 33664 32 (by decide +kernel)
private theorem maximumRange33696 : Checked (rawOK sweep capLookup) 33696 33728 :=
  checked_range _ 33696 32 (by decide +kernel)
private theorem maximumRange33728 : Checked (rawOK sweep capLookup) 33728 33760 :=
  checked_range _ 33728 32 (by decide +kernel)
private theorem maximumRange33760 : Checked (rawOK sweep capLookup) 33760 33792 :=
  checked_range _ 33760 32 (by decide +kernel)
theorem maximum32 : Checked (rawOK sweep capLookup) 32768 33792 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange32768 maximumRange32800) (Sweep.Checked.join maximumRange32832 maximumRange32864)) (Sweep.Checked.join (Sweep.Checked.join maximumRange32896 maximumRange32928) (Sweep.Checked.join maximumRange32960 maximumRange32992))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange33024 maximumRange33056) (Sweep.Checked.join maximumRange33088 maximumRange33120)) (Sweep.Checked.join (Sweep.Checked.join maximumRange33152 maximumRange33184) (Sweep.Checked.join maximumRange33216 maximumRange33248)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange33280 maximumRange33312) (Sweep.Checked.join maximumRange33344 maximumRange33376)) (Sweep.Checked.join (Sweep.Checked.join maximumRange33408 maximumRange33440) (Sweep.Checked.join maximumRange33472 maximumRange33504))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange33536 maximumRange33568) (Sweep.Checked.join maximumRange33600 maximumRange33632)) (Sweep.Checked.join (Sweep.Checked.join maximumRange33664 maximumRange33696) (Sweep.Checked.join maximumRange33728 maximumRange33760)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
