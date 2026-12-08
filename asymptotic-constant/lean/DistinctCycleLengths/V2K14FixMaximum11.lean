module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange11264 : Checked (rawOK sweep capLookup) 11264 11296 :=
  checked_range _ 11264 32 (by decide +kernel)
private theorem maximumRange11296 : Checked (rawOK sweep capLookup) 11296 11328 :=
  checked_range _ 11296 32 (by decide +kernel)
private theorem maximumRange11328 : Checked (rawOK sweep capLookup) 11328 11360 :=
  checked_range _ 11328 32 (by decide +kernel)
private theorem maximumRange11360 : Checked (rawOK sweep capLookup) 11360 11392 :=
  checked_range _ 11360 32 (by decide +kernel)
private theorem maximumRange11392 : Checked (rawOK sweep capLookup) 11392 11424 :=
  checked_range _ 11392 32 (by decide +kernel)
private theorem maximumRange11424 : Checked (rawOK sweep capLookup) 11424 11456 :=
  checked_range _ 11424 32 (by decide +kernel)
private theorem maximumRange11456 : Checked (rawOK sweep capLookup) 11456 11488 :=
  checked_range _ 11456 32 (by decide +kernel)
private theorem maximumRange11488 : Checked (rawOK sweep capLookup) 11488 11520 :=
  checked_range _ 11488 32 (by decide +kernel)
private theorem maximumRange11520 : Checked (rawOK sweep capLookup) 11520 11552 :=
  checked_range _ 11520 32 (by decide +kernel)
private theorem maximumRange11552 : Checked (rawOK sweep capLookup) 11552 11584 :=
  checked_range _ 11552 32 (by decide +kernel)
private theorem maximumRange11584 : Checked (rawOK sweep capLookup) 11584 11616 :=
  checked_range _ 11584 32 (by decide +kernel)
private theorem maximumRange11616 : Checked (rawOK sweep capLookup) 11616 11648 :=
  checked_range _ 11616 32 (by decide +kernel)
private theorem maximumRange11648 : Checked (rawOK sweep capLookup) 11648 11680 :=
  checked_range _ 11648 32 (by decide +kernel)
private theorem maximumRange11680 : Checked (rawOK sweep capLookup) 11680 11712 :=
  checked_range _ 11680 32 (by decide +kernel)
private theorem maximumRange11712 : Checked (rawOK sweep capLookup) 11712 11744 :=
  checked_range _ 11712 32 (by decide +kernel)
private theorem maximumRange11744 : Checked (rawOK sweep capLookup) 11744 11776 :=
  checked_range _ 11744 32 (by decide +kernel)
private theorem maximumRange11776 : Checked (rawOK sweep capLookup) 11776 11808 :=
  checked_range _ 11776 32 (by decide +kernel)
private theorem maximumRange11808 : Checked (rawOK sweep capLookup) 11808 11840 :=
  checked_range _ 11808 32 (by decide +kernel)
private theorem maximumRange11840 : Checked (rawOK sweep capLookup) 11840 11872 :=
  checked_range _ 11840 32 (by decide +kernel)
private theorem maximumRange11872 : Checked (rawOK sweep capLookup) 11872 11904 :=
  checked_range _ 11872 32 (by decide +kernel)
private theorem maximumRange11904 : Checked (rawOK sweep capLookup) 11904 11936 :=
  checked_range _ 11904 32 (by decide +kernel)
private theorem maximumRange11936 : Checked (rawOK sweep capLookup) 11936 11968 :=
  checked_range _ 11936 32 (by decide +kernel)
private theorem maximumRange11968 : Checked (rawOK sweep capLookup) 11968 12000 :=
  checked_range _ 11968 32 (by decide +kernel)
private theorem maximumRange12000 : Checked (rawOK sweep capLookup) 12000 12032 :=
  checked_range _ 12000 32 (by decide +kernel)
private theorem maximumRange12032 : Checked (rawOK sweep capLookup) 12032 12064 :=
  checked_range _ 12032 32 (by decide +kernel)
private theorem maximumRange12064 : Checked (rawOK sweep capLookup) 12064 12096 :=
  checked_range _ 12064 32 (by decide +kernel)
private theorem maximumRange12096 : Checked (rawOK sweep capLookup) 12096 12128 :=
  checked_range _ 12096 32 (by decide +kernel)
private theorem maximumRange12128 : Checked (rawOK sweep capLookup) 12128 12160 :=
  checked_range _ 12128 32 (by decide +kernel)
private theorem maximumRange12160 : Checked (rawOK sweep capLookup) 12160 12192 :=
  checked_range _ 12160 32 (by decide +kernel)
private theorem maximumRange12192 : Checked (rawOK sweep capLookup) 12192 12224 :=
  checked_range _ 12192 32 (by decide +kernel)
private theorem maximumRange12224 : Checked (rawOK sweep capLookup) 12224 12256 :=
  checked_range _ 12224 32 (by decide +kernel)
private theorem maximumRange12256 : Checked (rawOK sweep capLookup) 12256 12288 :=
  checked_range _ 12256 32 (by decide +kernel)
theorem maximum11 : Checked (rawOK sweep capLookup) 11264 12288 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange11264 maximumRange11296) (Sweep.Checked.join maximumRange11328 maximumRange11360)) (Sweep.Checked.join (Sweep.Checked.join maximumRange11392 maximumRange11424) (Sweep.Checked.join maximumRange11456 maximumRange11488))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange11520 maximumRange11552) (Sweep.Checked.join maximumRange11584 maximumRange11616)) (Sweep.Checked.join (Sweep.Checked.join maximumRange11648 maximumRange11680) (Sweep.Checked.join maximumRange11712 maximumRange11744)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange11776 maximumRange11808) (Sweep.Checked.join maximumRange11840 maximumRange11872)) (Sweep.Checked.join (Sweep.Checked.join maximumRange11904 maximumRange11936) (Sweep.Checked.join maximumRange11968 maximumRange12000))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange12032 maximumRange12064) (Sweep.Checked.join maximumRange12096 maximumRange12128)) (Sweep.Checked.join (Sweep.Checked.join maximumRange12160 maximumRange12192) (Sweep.Checked.join maximumRange12224 maximumRange12256)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
