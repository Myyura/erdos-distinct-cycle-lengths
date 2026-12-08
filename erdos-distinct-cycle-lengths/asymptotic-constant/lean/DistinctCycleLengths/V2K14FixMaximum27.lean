module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange27648 : Checked (rawOK sweep capLookup) 27648 27680 :=
  checked_range _ 27648 32 (by decide +kernel)
private theorem maximumRange27680 : Checked (rawOK sweep capLookup) 27680 27712 :=
  checked_range _ 27680 32 (by decide +kernel)
private theorem maximumRange27712 : Checked (rawOK sweep capLookup) 27712 27744 :=
  checked_range _ 27712 32 (by decide +kernel)
private theorem maximumRange27744 : Checked (rawOK sweep capLookup) 27744 27776 :=
  checked_range _ 27744 32 (by decide +kernel)
private theorem maximumRange27776 : Checked (rawOK sweep capLookup) 27776 27808 :=
  checked_range _ 27776 32 (by decide +kernel)
private theorem maximumRange27808 : Checked (rawOK sweep capLookup) 27808 27840 :=
  checked_range _ 27808 32 (by decide +kernel)
private theorem maximumRange27840 : Checked (rawOK sweep capLookup) 27840 27872 :=
  checked_range _ 27840 32 (by decide +kernel)
private theorem maximumRange27872 : Checked (rawOK sweep capLookup) 27872 27904 :=
  checked_range _ 27872 32 (by decide +kernel)
private theorem maximumRange27904 : Checked (rawOK sweep capLookup) 27904 27936 :=
  checked_range _ 27904 32 (by decide +kernel)
private theorem maximumRange27936 : Checked (rawOK sweep capLookup) 27936 27968 :=
  checked_range _ 27936 32 (by decide +kernel)
private theorem maximumRange27968 : Checked (rawOK sweep capLookup) 27968 28000 :=
  checked_range _ 27968 32 (by decide +kernel)
private theorem maximumRange28000 : Checked (rawOK sweep capLookup) 28000 28032 :=
  checked_range _ 28000 32 (by decide +kernel)
private theorem maximumRange28032 : Checked (rawOK sweep capLookup) 28032 28064 :=
  checked_range _ 28032 32 (by decide +kernel)
private theorem maximumRange28064 : Checked (rawOK sweep capLookup) 28064 28096 :=
  checked_range _ 28064 32 (by decide +kernel)
private theorem maximumRange28096 : Checked (rawOK sweep capLookup) 28096 28128 :=
  checked_range _ 28096 32 (by decide +kernel)
private theorem maximumRange28128 : Checked (rawOK sweep capLookup) 28128 28160 :=
  checked_range _ 28128 32 (by decide +kernel)
private theorem maximumRange28160 : Checked (rawOK sweep capLookup) 28160 28192 :=
  checked_range _ 28160 32 (by decide +kernel)
private theorem maximumRange28192 : Checked (rawOK sweep capLookup) 28192 28224 :=
  checked_range _ 28192 32 (by decide +kernel)
private theorem maximumRange28224 : Checked (rawOK sweep capLookup) 28224 28256 :=
  checked_range _ 28224 32 (by decide +kernel)
private theorem maximumRange28256 : Checked (rawOK sweep capLookup) 28256 28288 :=
  checked_range _ 28256 32 (by decide +kernel)
private theorem maximumRange28288 : Checked (rawOK sweep capLookup) 28288 28320 :=
  checked_range _ 28288 32 (by decide +kernel)
private theorem maximumRange28320 : Checked (rawOK sweep capLookup) 28320 28352 :=
  checked_range _ 28320 32 (by decide +kernel)
private theorem maximumRange28352 : Checked (rawOK sweep capLookup) 28352 28384 :=
  checked_range _ 28352 32 (by decide +kernel)
private theorem maximumRange28384 : Checked (rawOK sweep capLookup) 28384 28416 :=
  checked_range _ 28384 32 (by decide +kernel)
private theorem maximumRange28416 : Checked (rawOK sweep capLookup) 28416 28448 :=
  checked_range _ 28416 32 (by decide +kernel)
private theorem maximumRange28448 : Checked (rawOK sweep capLookup) 28448 28480 :=
  checked_range _ 28448 32 (by decide +kernel)
private theorem maximumRange28480 : Checked (rawOK sweep capLookup) 28480 28512 :=
  checked_range _ 28480 32 (by decide +kernel)
private theorem maximumRange28512 : Checked (rawOK sweep capLookup) 28512 28544 :=
  checked_range _ 28512 32 (by decide +kernel)
private theorem maximumRange28544 : Checked (rawOK sweep capLookup) 28544 28576 :=
  checked_range _ 28544 32 (by decide +kernel)
private theorem maximumRange28576 : Checked (rawOK sweep capLookup) 28576 28608 :=
  checked_range _ 28576 32 (by decide +kernel)
private theorem maximumRange28608 : Checked (rawOK sweep capLookup) 28608 28640 :=
  checked_range _ 28608 32 (by decide +kernel)
private theorem maximumRange28640 : Checked (rawOK sweep capLookup) 28640 28672 :=
  checked_range _ 28640 32 (by decide +kernel)
theorem maximum27 : Checked (rawOK sweep capLookup) 27648 28672 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange27648 maximumRange27680) (Sweep.Checked.join maximumRange27712 maximumRange27744)) (Sweep.Checked.join (Sweep.Checked.join maximumRange27776 maximumRange27808) (Sweep.Checked.join maximumRange27840 maximumRange27872))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange27904 maximumRange27936) (Sweep.Checked.join maximumRange27968 maximumRange28000)) (Sweep.Checked.join (Sweep.Checked.join maximumRange28032 maximumRange28064) (Sweep.Checked.join maximumRange28096 maximumRange28128)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange28160 maximumRange28192) (Sweep.Checked.join maximumRange28224 maximumRange28256)) (Sweep.Checked.join (Sweep.Checked.join maximumRange28288 maximumRange28320) (Sweep.Checked.join maximumRange28352 maximumRange28384))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange28416 maximumRange28448) (Sweep.Checked.join maximumRange28480 maximumRange28512)) (Sweep.Checked.join (Sweep.Checked.join maximumRange28544 maximumRange28576) (Sweep.Checked.join maximumRange28608 maximumRange28640)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
