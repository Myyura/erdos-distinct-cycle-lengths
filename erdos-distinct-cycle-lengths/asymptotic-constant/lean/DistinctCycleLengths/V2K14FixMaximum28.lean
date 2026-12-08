module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange28672 : Checked (rawOK sweep capLookup) 28672 28704 :=
  checked_range _ 28672 32 (by decide +kernel)
private theorem maximumRange28704 : Checked (rawOK sweep capLookup) 28704 28736 :=
  checked_range _ 28704 32 (by decide +kernel)
private theorem maximumRange28736 : Checked (rawOK sweep capLookup) 28736 28768 :=
  checked_range _ 28736 32 (by decide +kernel)
private theorem maximumRange28768 : Checked (rawOK sweep capLookup) 28768 28800 :=
  checked_range _ 28768 32 (by decide +kernel)
private theorem maximumRange28800 : Checked (rawOK sweep capLookup) 28800 28832 :=
  checked_range _ 28800 32 (by decide +kernel)
private theorem maximumRange28832 : Checked (rawOK sweep capLookup) 28832 28864 :=
  checked_range _ 28832 32 (by decide +kernel)
private theorem maximumRange28864 : Checked (rawOK sweep capLookup) 28864 28896 :=
  checked_range _ 28864 32 (by decide +kernel)
private theorem maximumRange28896 : Checked (rawOK sweep capLookup) 28896 28928 :=
  checked_range _ 28896 32 (by decide +kernel)
private theorem maximumRange28928 : Checked (rawOK sweep capLookup) 28928 28960 :=
  checked_range _ 28928 32 (by decide +kernel)
private theorem maximumRange28960 : Checked (rawOK sweep capLookup) 28960 28992 :=
  checked_range _ 28960 32 (by decide +kernel)
private theorem maximumRange28992 : Checked (rawOK sweep capLookup) 28992 29024 :=
  checked_range _ 28992 32 (by decide +kernel)
private theorem maximumRange29024 : Checked (rawOK sweep capLookup) 29024 29056 :=
  checked_range _ 29024 32 (by decide +kernel)
private theorem maximumRange29056 : Checked (rawOK sweep capLookup) 29056 29088 :=
  checked_range _ 29056 32 (by decide +kernel)
private theorem maximumRange29088 : Checked (rawOK sweep capLookup) 29088 29120 :=
  checked_range _ 29088 32 (by decide +kernel)
private theorem maximumRange29120 : Checked (rawOK sweep capLookup) 29120 29152 :=
  checked_range _ 29120 32 (by decide +kernel)
private theorem maximumRange29152 : Checked (rawOK sweep capLookup) 29152 29184 :=
  checked_range _ 29152 32 (by decide +kernel)
private theorem maximumRange29184 : Checked (rawOK sweep capLookup) 29184 29216 :=
  checked_range _ 29184 32 (by decide +kernel)
private theorem maximumRange29216 : Checked (rawOK sweep capLookup) 29216 29248 :=
  checked_range _ 29216 32 (by decide +kernel)
private theorem maximumRange29248 : Checked (rawOK sweep capLookup) 29248 29280 :=
  checked_range _ 29248 32 (by decide +kernel)
private theorem maximumRange29280 : Checked (rawOK sweep capLookup) 29280 29312 :=
  checked_range _ 29280 32 (by decide +kernel)
private theorem maximumRange29312 : Checked (rawOK sweep capLookup) 29312 29344 :=
  checked_range _ 29312 32 (by decide +kernel)
private theorem maximumRange29344 : Checked (rawOK sweep capLookup) 29344 29376 :=
  checked_range _ 29344 32 (by decide +kernel)
private theorem maximumRange29376 : Checked (rawOK sweep capLookup) 29376 29408 :=
  checked_range _ 29376 32 (by decide +kernel)
private theorem maximumRange29408 : Checked (rawOK sweep capLookup) 29408 29440 :=
  checked_range _ 29408 32 (by decide +kernel)
private theorem maximumRange29440 : Checked (rawOK sweep capLookup) 29440 29472 :=
  checked_range _ 29440 32 (by decide +kernel)
private theorem maximumRange29472 : Checked (rawOK sweep capLookup) 29472 29504 :=
  checked_range _ 29472 32 (by decide +kernel)
private theorem maximumRange29504 : Checked (rawOK sweep capLookup) 29504 29536 :=
  checked_range _ 29504 32 (by decide +kernel)
private theorem maximumRange29536 : Checked (rawOK sweep capLookup) 29536 29568 :=
  checked_range _ 29536 32 (by decide +kernel)
private theorem maximumRange29568 : Checked (rawOK sweep capLookup) 29568 29600 :=
  checked_range _ 29568 32 (by decide +kernel)
private theorem maximumRange29600 : Checked (rawOK sweep capLookup) 29600 29632 :=
  checked_range _ 29600 32 (by decide +kernel)
private theorem maximumRange29632 : Checked (rawOK sweep capLookup) 29632 29664 :=
  checked_range _ 29632 32 (by decide +kernel)
private theorem maximumRange29664 : Checked (rawOK sweep capLookup) 29664 29696 :=
  checked_range _ 29664 32 (by decide +kernel)
theorem maximum28 : Checked (rawOK sweep capLookup) 28672 29696 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange28672 maximumRange28704) (Sweep.Checked.join maximumRange28736 maximumRange28768)) (Sweep.Checked.join (Sweep.Checked.join maximumRange28800 maximumRange28832) (Sweep.Checked.join maximumRange28864 maximumRange28896))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange28928 maximumRange28960) (Sweep.Checked.join maximumRange28992 maximumRange29024)) (Sweep.Checked.join (Sweep.Checked.join maximumRange29056 maximumRange29088) (Sweep.Checked.join maximumRange29120 maximumRange29152)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange29184 maximumRange29216) (Sweep.Checked.join maximumRange29248 maximumRange29280)) (Sweep.Checked.join (Sweep.Checked.join maximumRange29312 maximumRange29344) (Sweep.Checked.join maximumRange29376 maximumRange29408))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange29440 maximumRange29472) (Sweep.Checked.join maximumRange29504 maximumRange29536)) (Sweep.Checked.join (Sweep.Checked.join maximumRange29568 maximumRange29600) (Sweep.Checked.join maximumRange29632 maximumRange29664)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
