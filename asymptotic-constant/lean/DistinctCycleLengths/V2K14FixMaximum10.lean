module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange10240 : Checked (rawOK sweep capLookup) 10240 10272 :=
  checked_range _ 10240 32 (by decide +kernel)
private theorem maximumRange10272 : Checked (rawOK sweep capLookup) 10272 10304 :=
  checked_range _ 10272 32 (by decide +kernel)
private theorem maximumRange10304 : Checked (rawOK sweep capLookup) 10304 10336 :=
  checked_range _ 10304 32 (by decide +kernel)
private theorem maximumRange10336 : Checked (rawOK sweep capLookup) 10336 10368 :=
  checked_range _ 10336 32 (by decide +kernel)
private theorem maximumRange10368 : Checked (rawOK sweep capLookup) 10368 10400 :=
  checked_range _ 10368 32 (by decide +kernel)
private theorem maximumRange10400 : Checked (rawOK sweep capLookup) 10400 10432 :=
  checked_range _ 10400 32 (by decide +kernel)
private theorem maximumRange10432 : Checked (rawOK sweep capLookup) 10432 10464 :=
  checked_range _ 10432 32 (by decide +kernel)
private theorem maximumRange10464 : Checked (rawOK sweep capLookup) 10464 10496 :=
  checked_range _ 10464 32 (by decide +kernel)
private theorem maximumRange10496 : Checked (rawOK sweep capLookup) 10496 10528 :=
  checked_range _ 10496 32 (by decide +kernel)
private theorem maximumRange10528 : Checked (rawOK sweep capLookup) 10528 10560 :=
  checked_range _ 10528 32 (by decide +kernel)
private theorem maximumRange10560 : Checked (rawOK sweep capLookup) 10560 10592 :=
  checked_range _ 10560 32 (by decide +kernel)
private theorem maximumRange10592 : Checked (rawOK sweep capLookup) 10592 10624 :=
  checked_range _ 10592 32 (by decide +kernel)
private theorem maximumRange10624 : Checked (rawOK sweep capLookup) 10624 10656 :=
  checked_range _ 10624 32 (by decide +kernel)
private theorem maximumRange10656 : Checked (rawOK sweep capLookup) 10656 10688 :=
  checked_range _ 10656 32 (by decide +kernel)
private theorem maximumRange10688 : Checked (rawOK sweep capLookup) 10688 10720 :=
  checked_range _ 10688 32 (by decide +kernel)
private theorem maximumRange10720 : Checked (rawOK sweep capLookup) 10720 10752 :=
  checked_range _ 10720 32 (by decide +kernel)
private theorem maximumRange10752 : Checked (rawOK sweep capLookup) 10752 10784 :=
  checked_range _ 10752 32 (by decide +kernel)
private theorem maximumRange10784 : Checked (rawOK sweep capLookup) 10784 10816 :=
  checked_range _ 10784 32 (by decide +kernel)
private theorem maximumRange10816 : Checked (rawOK sweep capLookup) 10816 10848 :=
  checked_range _ 10816 32 (by decide +kernel)
private theorem maximumRange10848 : Checked (rawOK sweep capLookup) 10848 10880 :=
  checked_range _ 10848 32 (by decide +kernel)
private theorem maximumRange10880 : Checked (rawOK sweep capLookup) 10880 10912 :=
  checked_range _ 10880 32 (by decide +kernel)
private theorem maximumRange10912 : Checked (rawOK sweep capLookup) 10912 10944 :=
  checked_range _ 10912 32 (by decide +kernel)
private theorem maximumRange10944 : Checked (rawOK sweep capLookup) 10944 10976 :=
  checked_range _ 10944 32 (by decide +kernel)
private theorem maximumRange10976 : Checked (rawOK sweep capLookup) 10976 11008 :=
  checked_range _ 10976 32 (by decide +kernel)
private theorem maximumRange11008 : Checked (rawOK sweep capLookup) 11008 11040 :=
  checked_range _ 11008 32 (by decide +kernel)
private theorem maximumRange11040 : Checked (rawOK sweep capLookup) 11040 11072 :=
  checked_range _ 11040 32 (by decide +kernel)
private theorem maximumRange11072 : Checked (rawOK sweep capLookup) 11072 11104 :=
  checked_range _ 11072 32 (by decide +kernel)
private theorem maximumRange11104 : Checked (rawOK sweep capLookup) 11104 11136 :=
  checked_range _ 11104 32 (by decide +kernel)
private theorem maximumRange11136 : Checked (rawOK sweep capLookup) 11136 11168 :=
  checked_range _ 11136 32 (by decide +kernel)
private theorem maximumRange11168 : Checked (rawOK sweep capLookup) 11168 11200 :=
  checked_range _ 11168 32 (by decide +kernel)
private theorem maximumRange11200 : Checked (rawOK sweep capLookup) 11200 11232 :=
  checked_range _ 11200 32 (by decide +kernel)
private theorem maximumRange11232 : Checked (rawOK sweep capLookup) 11232 11264 :=
  checked_range _ 11232 32 (by decide +kernel)
theorem maximum10 : Checked (rawOK sweep capLookup) 10240 11264 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange10240 maximumRange10272) (Sweep.Checked.join maximumRange10304 maximumRange10336)) (Sweep.Checked.join (Sweep.Checked.join maximumRange10368 maximumRange10400) (Sweep.Checked.join maximumRange10432 maximumRange10464))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange10496 maximumRange10528) (Sweep.Checked.join maximumRange10560 maximumRange10592)) (Sweep.Checked.join (Sweep.Checked.join maximumRange10624 maximumRange10656) (Sweep.Checked.join maximumRange10688 maximumRange10720)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange10752 maximumRange10784) (Sweep.Checked.join maximumRange10816 maximumRange10848)) (Sweep.Checked.join (Sweep.Checked.join maximumRange10880 maximumRange10912) (Sweep.Checked.join maximumRange10944 maximumRange10976))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange11008 maximumRange11040) (Sweep.Checked.join maximumRange11072 maximumRange11104)) (Sweep.Checked.join (Sweep.Checked.join maximumRange11136 maximumRange11168) (Sweep.Checked.join maximumRange11200 maximumRange11232)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
