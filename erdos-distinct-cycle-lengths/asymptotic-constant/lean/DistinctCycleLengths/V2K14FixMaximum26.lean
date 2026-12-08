module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange26624 : Checked (rawOK sweep capLookup) 26624 26656 :=
  checked_range _ 26624 32 (by decide +kernel)
private theorem maximumRange26656 : Checked (rawOK sweep capLookup) 26656 26688 :=
  checked_range _ 26656 32 (by decide +kernel)
private theorem maximumRange26688 : Checked (rawOK sweep capLookup) 26688 26720 :=
  checked_range _ 26688 32 (by decide +kernel)
private theorem maximumRange26720 : Checked (rawOK sweep capLookup) 26720 26752 :=
  checked_range _ 26720 32 (by decide +kernel)
private theorem maximumRange26752 : Checked (rawOK sweep capLookup) 26752 26784 :=
  checked_range _ 26752 32 (by decide +kernel)
private theorem maximumRange26784 : Checked (rawOK sweep capLookup) 26784 26816 :=
  checked_range _ 26784 32 (by decide +kernel)
private theorem maximumRange26816 : Checked (rawOK sweep capLookup) 26816 26848 :=
  checked_range _ 26816 32 (by decide +kernel)
private theorem maximumRange26848 : Checked (rawOK sweep capLookup) 26848 26880 :=
  checked_range _ 26848 32 (by decide +kernel)
private theorem maximumRange26880 : Checked (rawOK sweep capLookup) 26880 26912 :=
  checked_range _ 26880 32 (by decide +kernel)
private theorem maximumRange26912 : Checked (rawOK sweep capLookup) 26912 26944 :=
  checked_range _ 26912 32 (by decide +kernel)
private theorem maximumRange26944 : Checked (rawOK sweep capLookup) 26944 26976 :=
  checked_range _ 26944 32 (by decide +kernel)
private theorem maximumRange26976 : Checked (rawOK sweep capLookup) 26976 27008 :=
  checked_range _ 26976 32 (by decide +kernel)
private theorem maximumRange27008 : Checked (rawOK sweep capLookup) 27008 27040 :=
  checked_range _ 27008 32 (by decide +kernel)
private theorem maximumRange27040 : Checked (rawOK sweep capLookup) 27040 27072 :=
  checked_range _ 27040 32 (by decide +kernel)
private theorem maximumRange27072 : Checked (rawOK sweep capLookup) 27072 27104 :=
  checked_range _ 27072 32 (by decide +kernel)
private theorem maximumRange27104 : Checked (rawOK sweep capLookup) 27104 27136 :=
  checked_range _ 27104 32 (by decide +kernel)
private theorem maximumRange27136 : Checked (rawOK sweep capLookup) 27136 27168 :=
  checked_range _ 27136 32 (by decide +kernel)
private theorem maximumRange27168 : Checked (rawOK sweep capLookup) 27168 27200 :=
  checked_range _ 27168 32 (by decide +kernel)
private theorem maximumRange27200 : Checked (rawOK sweep capLookup) 27200 27232 :=
  checked_range _ 27200 32 (by decide +kernel)
private theorem maximumRange27232 : Checked (rawOK sweep capLookup) 27232 27264 :=
  checked_range _ 27232 32 (by decide +kernel)
private theorem maximumRange27264 : Checked (rawOK sweep capLookup) 27264 27296 :=
  checked_range _ 27264 32 (by decide +kernel)
private theorem maximumRange27296 : Checked (rawOK sweep capLookup) 27296 27328 :=
  checked_range _ 27296 32 (by decide +kernel)
private theorem maximumRange27328 : Checked (rawOK sweep capLookup) 27328 27360 :=
  checked_range _ 27328 32 (by decide +kernel)
private theorem maximumRange27360 : Checked (rawOK sweep capLookup) 27360 27392 :=
  checked_range _ 27360 32 (by decide +kernel)
private theorem maximumRange27392 : Checked (rawOK sweep capLookup) 27392 27424 :=
  checked_range _ 27392 32 (by decide +kernel)
private theorem maximumRange27424 : Checked (rawOK sweep capLookup) 27424 27456 :=
  checked_range _ 27424 32 (by decide +kernel)
private theorem maximumRange27456 : Checked (rawOK sweep capLookup) 27456 27488 :=
  checked_range _ 27456 32 (by decide +kernel)
private theorem maximumRange27488 : Checked (rawOK sweep capLookup) 27488 27520 :=
  checked_range _ 27488 32 (by decide +kernel)
private theorem maximumRange27520 : Checked (rawOK sweep capLookup) 27520 27552 :=
  checked_range _ 27520 32 (by decide +kernel)
private theorem maximumRange27552 : Checked (rawOK sweep capLookup) 27552 27584 :=
  checked_range _ 27552 32 (by decide +kernel)
private theorem maximumRange27584 : Checked (rawOK sweep capLookup) 27584 27616 :=
  checked_range _ 27584 32 (by decide +kernel)
private theorem maximumRange27616 : Checked (rawOK sweep capLookup) 27616 27648 :=
  checked_range _ 27616 32 (by decide +kernel)
theorem maximum26 : Checked (rawOK sweep capLookup) 26624 27648 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange26624 maximumRange26656) (Sweep.Checked.join maximumRange26688 maximumRange26720)) (Sweep.Checked.join (Sweep.Checked.join maximumRange26752 maximumRange26784) (Sweep.Checked.join maximumRange26816 maximumRange26848))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange26880 maximumRange26912) (Sweep.Checked.join maximumRange26944 maximumRange26976)) (Sweep.Checked.join (Sweep.Checked.join maximumRange27008 maximumRange27040) (Sweep.Checked.join maximumRange27072 maximumRange27104)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange27136 maximumRange27168) (Sweep.Checked.join maximumRange27200 maximumRange27232)) (Sweep.Checked.join (Sweep.Checked.join maximumRange27264 maximumRange27296) (Sweep.Checked.join maximumRange27328 maximumRange27360))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange27392 maximumRange27424) (Sweep.Checked.join maximumRange27456 maximumRange27488)) (Sweep.Checked.join (Sweep.Checked.join maximumRange27520 maximumRange27552) (Sweep.Checked.join maximumRange27584 maximumRange27616)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
