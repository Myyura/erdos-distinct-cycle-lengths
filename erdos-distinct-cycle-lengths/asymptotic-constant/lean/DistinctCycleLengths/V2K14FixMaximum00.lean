module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange0 : Checked (rawOK sweep capLookup) 0 32 :=
  checked_range _ 0 32 (by decide +kernel)
private theorem maximumRange32 : Checked (rawOK sweep capLookup) 32 64 :=
  checked_range _ 32 32 (by decide +kernel)
private theorem maximumRange64 : Checked (rawOK sweep capLookup) 64 96 :=
  checked_range _ 64 32 (by decide +kernel)
private theorem maximumRange96 : Checked (rawOK sweep capLookup) 96 128 :=
  checked_range _ 96 32 (by decide +kernel)
private theorem maximumRange128 : Checked (rawOK sweep capLookup) 128 160 :=
  checked_range _ 128 32 (by decide +kernel)
private theorem maximumRange160 : Checked (rawOK sweep capLookup) 160 192 :=
  checked_range _ 160 32 (by decide +kernel)
private theorem maximumRange192 : Checked (rawOK sweep capLookup) 192 224 :=
  checked_range _ 192 32 (by decide +kernel)
private theorem maximumRange224 : Checked (rawOK sweep capLookup) 224 256 :=
  checked_range _ 224 32 (by decide +kernel)
private theorem maximumRange256 : Checked (rawOK sweep capLookup) 256 288 :=
  checked_range _ 256 32 (by decide +kernel)
private theorem maximumRange288 : Checked (rawOK sweep capLookup) 288 320 :=
  checked_range _ 288 32 (by decide +kernel)
private theorem maximumRange320 : Checked (rawOK sweep capLookup) 320 352 :=
  checked_range _ 320 32 (by decide +kernel)
private theorem maximumRange352 : Checked (rawOK sweep capLookup) 352 384 :=
  checked_range _ 352 32 (by decide +kernel)
private theorem maximumRange384 : Checked (rawOK sweep capLookup) 384 416 :=
  checked_range _ 384 32 (by decide +kernel)
private theorem maximumRange416 : Checked (rawOK sweep capLookup) 416 448 :=
  checked_range _ 416 32 (by decide +kernel)
private theorem maximumRange448 : Checked (rawOK sweep capLookup) 448 480 :=
  checked_range _ 448 32 (by decide +kernel)
private theorem maximumRange480 : Checked (rawOK sweep capLookup) 480 512 :=
  checked_range _ 480 32 (by decide +kernel)
private theorem maximumRange512 : Checked (rawOK sweep capLookup) 512 544 :=
  checked_range _ 512 32 (by decide +kernel)
private theorem maximumRange544 : Checked (rawOK sweep capLookup) 544 576 :=
  checked_range _ 544 32 (by decide +kernel)
private theorem maximumRange576 : Checked (rawOK sweep capLookup) 576 608 :=
  checked_range _ 576 32 (by decide +kernel)
private theorem maximumRange608 : Checked (rawOK sweep capLookup) 608 640 :=
  checked_range _ 608 32 (by decide +kernel)
private theorem maximumRange640 : Checked (rawOK sweep capLookup) 640 672 :=
  checked_range _ 640 32 (by decide +kernel)
private theorem maximumRange672 : Checked (rawOK sweep capLookup) 672 704 :=
  checked_range _ 672 32 (by decide +kernel)
private theorem maximumRange704 : Checked (rawOK sweep capLookup) 704 736 :=
  checked_range _ 704 32 (by decide +kernel)
private theorem maximumRange736 : Checked (rawOK sweep capLookup) 736 768 :=
  checked_range _ 736 32 (by decide +kernel)
private theorem maximumRange768 : Checked (rawOK sweep capLookup) 768 800 :=
  checked_range _ 768 32 (by decide +kernel)
private theorem maximumRange800 : Checked (rawOK sweep capLookup) 800 832 :=
  checked_range _ 800 32 (by decide +kernel)
private theorem maximumRange832 : Checked (rawOK sweep capLookup) 832 864 :=
  checked_range _ 832 32 (by decide +kernel)
private theorem maximumRange864 : Checked (rawOK sweep capLookup) 864 896 :=
  checked_range _ 864 32 (by decide +kernel)
private theorem maximumRange896 : Checked (rawOK sweep capLookup) 896 928 :=
  checked_range _ 896 32 (by decide +kernel)
private theorem maximumRange928 : Checked (rawOK sweep capLookup) 928 960 :=
  checked_range _ 928 32 (by decide +kernel)
private theorem maximumRange960 : Checked (rawOK sweep capLookup) 960 992 :=
  checked_range _ 960 32 (by decide +kernel)
private theorem maximumRange992 : Checked (rawOK sweep capLookup) 992 1024 :=
  checked_range _ 992 32 (by decide +kernel)
theorem maximum0 : Checked (rawOK sweep capLookup) 0 1024 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange0 maximumRange32) (Sweep.Checked.join maximumRange64 maximumRange96)) (Sweep.Checked.join (Sweep.Checked.join maximumRange128 maximumRange160) (Sweep.Checked.join maximumRange192 maximumRange224))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange256 maximumRange288) (Sweep.Checked.join maximumRange320 maximumRange352)) (Sweep.Checked.join (Sweep.Checked.join maximumRange384 maximumRange416) (Sweep.Checked.join maximumRange448 maximumRange480)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange512 maximumRange544) (Sweep.Checked.join maximumRange576 maximumRange608)) (Sweep.Checked.join (Sweep.Checked.join maximumRange640 maximumRange672) (Sweep.Checked.join maximumRange704 maximumRange736))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange768 maximumRange800) (Sweep.Checked.join maximumRange832 maximumRange864)) (Sweep.Checked.join (Sweep.Checked.join maximumRange896 maximumRange928) (Sweep.Checked.join maximumRange960 maximumRange992)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
