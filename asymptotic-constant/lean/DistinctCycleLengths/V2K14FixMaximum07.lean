module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange7168 : Checked (rawOK sweep capLookup) 7168 7200 :=
  checked_range _ 7168 32 (by decide +kernel)
private theorem maximumRange7200 : Checked (rawOK sweep capLookup) 7200 7232 :=
  checked_range _ 7200 32 (by decide +kernel)
private theorem maximumRange7232 : Checked (rawOK sweep capLookup) 7232 7264 :=
  checked_range _ 7232 32 (by decide +kernel)
private theorem maximumRange7264 : Checked (rawOK sweep capLookup) 7264 7296 :=
  checked_range _ 7264 32 (by decide +kernel)
private theorem maximumRange7296 : Checked (rawOK sweep capLookup) 7296 7328 :=
  checked_range _ 7296 32 (by decide +kernel)
private theorem maximumRange7328 : Checked (rawOK sweep capLookup) 7328 7360 :=
  checked_range _ 7328 32 (by decide +kernel)
private theorem maximumRange7360 : Checked (rawOK sweep capLookup) 7360 7392 :=
  checked_range _ 7360 32 (by decide +kernel)
private theorem maximumRange7392 : Checked (rawOK sweep capLookup) 7392 7424 :=
  checked_range _ 7392 32 (by decide +kernel)
private theorem maximumRange7424 : Checked (rawOK sweep capLookup) 7424 7456 :=
  checked_range _ 7424 32 (by decide +kernel)
private theorem maximumRange7456 : Checked (rawOK sweep capLookup) 7456 7488 :=
  checked_range _ 7456 32 (by decide +kernel)
private theorem maximumRange7488 : Checked (rawOK sweep capLookup) 7488 7520 :=
  checked_range _ 7488 32 (by decide +kernel)
private theorem maximumRange7520 : Checked (rawOK sweep capLookup) 7520 7552 :=
  checked_range _ 7520 32 (by decide +kernel)
private theorem maximumRange7552 : Checked (rawOK sweep capLookup) 7552 7584 :=
  checked_range _ 7552 32 (by decide +kernel)
private theorem maximumRange7584 : Checked (rawOK sweep capLookup) 7584 7616 :=
  checked_range _ 7584 32 (by decide +kernel)
private theorem maximumRange7616 : Checked (rawOK sweep capLookup) 7616 7648 :=
  checked_range _ 7616 32 (by decide +kernel)
private theorem maximumRange7648 : Checked (rawOK sweep capLookup) 7648 7680 :=
  checked_range _ 7648 32 (by decide +kernel)
private theorem maximumRange7680 : Checked (rawOK sweep capLookup) 7680 7712 :=
  checked_range _ 7680 32 (by decide +kernel)
private theorem maximumRange7712 : Checked (rawOK sweep capLookup) 7712 7744 :=
  checked_range _ 7712 32 (by decide +kernel)
private theorem maximumRange7744 : Checked (rawOK sweep capLookup) 7744 7776 :=
  checked_range _ 7744 32 (by decide +kernel)
private theorem maximumRange7776 : Checked (rawOK sweep capLookup) 7776 7808 :=
  checked_range _ 7776 32 (by decide +kernel)
private theorem maximumRange7808 : Checked (rawOK sweep capLookup) 7808 7840 :=
  checked_range _ 7808 32 (by decide +kernel)
private theorem maximumRange7840 : Checked (rawOK sweep capLookup) 7840 7872 :=
  checked_range _ 7840 32 (by decide +kernel)
private theorem maximumRange7872 : Checked (rawOK sweep capLookup) 7872 7904 :=
  checked_range _ 7872 32 (by decide +kernel)
private theorem maximumRange7904 : Checked (rawOK sweep capLookup) 7904 7936 :=
  checked_range _ 7904 32 (by decide +kernel)
private theorem maximumRange7936 : Checked (rawOK sweep capLookup) 7936 7968 :=
  checked_range _ 7936 32 (by decide +kernel)
private theorem maximumRange7968 : Checked (rawOK sweep capLookup) 7968 8000 :=
  checked_range _ 7968 32 (by decide +kernel)
private theorem maximumRange8000 : Checked (rawOK sweep capLookup) 8000 8032 :=
  checked_range _ 8000 32 (by decide +kernel)
private theorem maximumRange8032 : Checked (rawOK sweep capLookup) 8032 8064 :=
  checked_range _ 8032 32 (by decide +kernel)
private theorem maximumRange8064 : Checked (rawOK sweep capLookup) 8064 8096 :=
  checked_range _ 8064 32 (by decide +kernel)
private theorem maximumRange8096 : Checked (rawOK sweep capLookup) 8096 8128 :=
  checked_range _ 8096 32 (by decide +kernel)
private theorem maximumRange8128 : Checked (rawOK sweep capLookup) 8128 8160 :=
  checked_range _ 8128 32 (by decide +kernel)
private theorem maximumRange8160 : Checked (rawOK sweep capLookup) 8160 8192 :=
  checked_range _ 8160 32 (by decide +kernel)
theorem maximum7 : Checked (rawOK sweep capLookup) 7168 8192 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange7168 maximumRange7200) (Sweep.Checked.join maximumRange7232 maximumRange7264)) (Sweep.Checked.join (Sweep.Checked.join maximumRange7296 maximumRange7328) (Sweep.Checked.join maximumRange7360 maximumRange7392))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange7424 maximumRange7456) (Sweep.Checked.join maximumRange7488 maximumRange7520)) (Sweep.Checked.join (Sweep.Checked.join maximumRange7552 maximumRange7584) (Sweep.Checked.join maximumRange7616 maximumRange7648)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange7680 maximumRange7712) (Sweep.Checked.join maximumRange7744 maximumRange7776)) (Sweep.Checked.join (Sweep.Checked.join maximumRange7808 maximumRange7840) (Sweep.Checked.join maximumRange7872 maximumRange7904))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange7936 maximumRange7968) (Sweep.Checked.join maximumRange8000 maximumRange8032)) (Sweep.Checked.join (Sweep.Checked.join maximumRange8064 maximumRange8096) (Sweep.Checked.join maximumRange8128 maximumRange8160)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
