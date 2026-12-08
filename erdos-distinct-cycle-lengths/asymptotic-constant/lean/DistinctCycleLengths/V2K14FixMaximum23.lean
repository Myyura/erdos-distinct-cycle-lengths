module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange23552 : Checked (rawOK sweep capLookup) 23552 23584 :=
  checked_range _ 23552 32 (by decide +kernel)
private theorem maximumRange23584 : Checked (rawOK sweep capLookup) 23584 23616 :=
  checked_range _ 23584 32 (by decide +kernel)
private theorem maximumRange23616 : Checked (rawOK sweep capLookup) 23616 23648 :=
  checked_range _ 23616 32 (by decide +kernel)
private theorem maximumRange23648 : Checked (rawOK sweep capLookup) 23648 23680 :=
  checked_range _ 23648 32 (by decide +kernel)
private theorem maximumRange23680 : Checked (rawOK sweep capLookup) 23680 23712 :=
  checked_range _ 23680 32 (by decide +kernel)
private theorem maximumRange23712 : Checked (rawOK sweep capLookup) 23712 23744 :=
  checked_range _ 23712 32 (by decide +kernel)
private theorem maximumRange23744 : Checked (rawOK sweep capLookup) 23744 23776 :=
  checked_range _ 23744 32 (by decide +kernel)
private theorem maximumRange23776 : Checked (rawOK sweep capLookup) 23776 23808 :=
  checked_range _ 23776 32 (by decide +kernel)
private theorem maximumRange23808 : Checked (rawOK sweep capLookup) 23808 23840 :=
  checked_range _ 23808 32 (by decide +kernel)
private theorem maximumRange23840 : Checked (rawOK sweep capLookup) 23840 23872 :=
  checked_range _ 23840 32 (by decide +kernel)
private theorem maximumRange23872 : Checked (rawOK sweep capLookup) 23872 23904 :=
  checked_range _ 23872 32 (by decide +kernel)
private theorem maximumRange23904 : Checked (rawOK sweep capLookup) 23904 23936 :=
  checked_range _ 23904 32 (by decide +kernel)
private theorem maximumRange23936 : Checked (rawOK sweep capLookup) 23936 23968 :=
  checked_range _ 23936 32 (by decide +kernel)
private theorem maximumRange23968 : Checked (rawOK sweep capLookup) 23968 24000 :=
  checked_range _ 23968 32 (by decide +kernel)
private theorem maximumRange24000 : Checked (rawOK sweep capLookup) 24000 24032 :=
  checked_range _ 24000 32 (by decide +kernel)
private theorem maximumRange24032 : Checked (rawOK sweep capLookup) 24032 24064 :=
  checked_range _ 24032 32 (by decide +kernel)
private theorem maximumRange24064 : Checked (rawOK sweep capLookup) 24064 24096 :=
  checked_range _ 24064 32 (by decide +kernel)
private theorem maximumRange24096 : Checked (rawOK sweep capLookup) 24096 24128 :=
  checked_range _ 24096 32 (by decide +kernel)
private theorem maximumRange24128 : Checked (rawOK sweep capLookup) 24128 24160 :=
  checked_range _ 24128 32 (by decide +kernel)
private theorem maximumRange24160 : Checked (rawOK sweep capLookup) 24160 24192 :=
  checked_range _ 24160 32 (by decide +kernel)
private theorem maximumRange24192 : Checked (rawOK sweep capLookup) 24192 24224 :=
  checked_range _ 24192 32 (by decide +kernel)
private theorem maximumRange24224 : Checked (rawOK sweep capLookup) 24224 24256 :=
  checked_range _ 24224 32 (by decide +kernel)
private theorem maximumRange24256 : Checked (rawOK sweep capLookup) 24256 24288 :=
  checked_range _ 24256 32 (by decide +kernel)
private theorem maximumRange24288 : Checked (rawOK sweep capLookup) 24288 24320 :=
  checked_range _ 24288 32 (by decide +kernel)
private theorem maximumRange24320 : Checked (rawOK sweep capLookup) 24320 24352 :=
  checked_range _ 24320 32 (by decide +kernel)
private theorem maximumRange24352 : Checked (rawOK sweep capLookup) 24352 24384 :=
  checked_range _ 24352 32 (by decide +kernel)
private theorem maximumRange24384 : Checked (rawOK sweep capLookup) 24384 24416 :=
  checked_range _ 24384 32 (by decide +kernel)
private theorem maximumRange24416 : Checked (rawOK sweep capLookup) 24416 24448 :=
  checked_range _ 24416 32 (by decide +kernel)
private theorem maximumRange24448 : Checked (rawOK sweep capLookup) 24448 24480 :=
  checked_range _ 24448 32 (by decide +kernel)
private theorem maximumRange24480 : Checked (rawOK sweep capLookup) 24480 24512 :=
  checked_range _ 24480 32 (by decide +kernel)
private theorem maximumRange24512 : Checked (rawOK sweep capLookup) 24512 24544 :=
  checked_range _ 24512 32 (by decide +kernel)
private theorem maximumRange24544 : Checked (rawOK sweep capLookup) 24544 24576 :=
  checked_range _ 24544 32 (by decide +kernel)
theorem maximum23 : Checked (rawOK sweep capLookup) 23552 24576 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange23552 maximumRange23584) (Sweep.Checked.join maximumRange23616 maximumRange23648)) (Sweep.Checked.join (Sweep.Checked.join maximumRange23680 maximumRange23712) (Sweep.Checked.join maximumRange23744 maximumRange23776))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange23808 maximumRange23840) (Sweep.Checked.join maximumRange23872 maximumRange23904)) (Sweep.Checked.join (Sweep.Checked.join maximumRange23936 maximumRange23968) (Sweep.Checked.join maximumRange24000 maximumRange24032)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange24064 maximumRange24096) (Sweep.Checked.join maximumRange24128 maximumRange24160)) (Sweep.Checked.join (Sweep.Checked.join maximumRange24192 maximumRange24224) (Sweep.Checked.join maximumRange24256 maximumRange24288))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange24320 maximumRange24352) (Sweep.Checked.join maximumRange24384 maximumRange24416)) (Sweep.Checked.join (Sweep.Checked.join maximumRange24448 maximumRange24480) (Sweep.Checked.join maximumRange24512 maximumRange24544)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
