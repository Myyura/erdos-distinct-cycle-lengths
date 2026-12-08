module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange47104 : Checked (rawOK sweep capLookup) 47104 47136 :=
  checked_range _ 47104 32 (by decide +kernel)
private theorem maximumRange47136 : Checked (rawOK sweep capLookup) 47136 47168 :=
  checked_range _ 47136 32 (by decide +kernel)
private theorem maximumRange47168 : Checked (rawOK sweep capLookup) 47168 47200 :=
  checked_range _ 47168 32 (by decide +kernel)
private theorem maximumRange47200 : Checked (rawOK sweep capLookup) 47200 47232 :=
  checked_range _ 47200 32 (by decide +kernel)
private theorem maximumRange47232 : Checked (rawOK sweep capLookup) 47232 47264 :=
  checked_range _ 47232 32 (by decide +kernel)
private theorem maximumRange47264 : Checked (rawOK sweep capLookup) 47264 47296 :=
  checked_range _ 47264 32 (by decide +kernel)
private theorem maximumRange47296 : Checked (rawOK sweep capLookup) 47296 47328 :=
  checked_range _ 47296 32 (by decide +kernel)
private theorem maximumRange47328 : Checked (rawOK sweep capLookup) 47328 47360 :=
  checked_range _ 47328 32 (by decide +kernel)
private theorem maximumRange47360 : Checked (rawOK sweep capLookup) 47360 47392 :=
  checked_range _ 47360 32 (by decide +kernel)
private theorem maximumRange47392 : Checked (rawOK sweep capLookup) 47392 47424 :=
  checked_range _ 47392 32 (by decide +kernel)
private theorem maximumRange47424 : Checked (rawOK sweep capLookup) 47424 47456 :=
  checked_range _ 47424 32 (by decide +kernel)
private theorem maximumRange47456 : Checked (rawOK sweep capLookup) 47456 47488 :=
  checked_range _ 47456 32 (by decide +kernel)
private theorem maximumRange47488 : Checked (rawOK sweep capLookup) 47488 47520 :=
  checked_range _ 47488 32 (by decide +kernel)
private theorem maximumRange47520 : Checked (rawOK sweep capLookup) 47520 47552 :=
  checked_range _ 47520 32 (by decide +kernel)
private theorem maximumRange47552 : Checked (rawOK sweep capLookup) 47552 47584 :=
  checked_range _ 47552 32 (by decide +kernel)
private theorem maximumRange47584 : Checked (rawOK sweep capLookup) 47584 47616 :=
  checked_range _ 47584 32 (by decide +kernel)
private theorem maximumRange47616 : Checked (rawOK sweep capLookup) 47616 47648 :=
  checked_range _ 47616 32 (by decide +kernel)
private theorem maximumRange47648 : Checked (rawOK sweep capLookup) 47648 47680 :=
  checked_range _ 47648 32 (by decide +kernel)
private theorem maximumRange47680 : Checked (rawOK sweep capLookup) 47680 47712 :=
  checked_range _ 47680 32 (by decide +kernel)
private theorem maximumRange47712 : Checked (rawOK sweep capLookup) 47712 47744 :=
  checked_range _ 47712 32 (by decide +kernel)
private theorem maximumRange47744 : Checked (rawOK sweep capLookup) 47744 47776 :=
  checked_range _ 47744 32 (by decide +kernel)
private theorem maximumRange47776 : Checked (rawOK sweep capLookup) 47776 47808 :=
  checked_range _ 47776 32 (by decide +kernel)
private theorem maximumRange47808 : Checked (rawOK sweep capLookup) 47808 47840 :=
  checked_range _ 47808 32 (by decide +kernel)
private theorem maximumRange47840 : Checked (rawOK sweep capLookup) 47840 47872 :=
  checked_range _ 47840 32 (by decide +kernel)
private theorem maximumRange47872 : Checked (rawOK sweep capLookup) 47872 47904 :=
  checked_range _ 47872 32 (by decide +kernel)
private theorem maximumRange47904 : Checked (rawOK sweep capLookup) 47904 47936 :=
  checked_range _ 47904 32 (by decide +kernel)
private theorem maximumRange47936 : Checked (rawOK sweep capLookup) 47936 47968 :=
  checked_range _ 47936 32 (by decide +kernel)
private theorem maximumRange47968 : Checked (rawOK sweep capLookup) 47968 48000 :=
  checked_range _ 47968 32 (by decide +kernel)
private theorem maximumRange48000 : Checked (rawOK sweep capLookup) 48000 48032 :=
  checked_range _ 48000 32 (by decide +kernel)
private theorem maximumRange48032 : Checked (rawOK sweep capLookup) 48032 48064 :=
  checked_range _ 48032 32 (by decide +kernel)
private theorem maximumRange48064 : Checked (rawOK sweep capLookup) 48064 48096 :=
  checked_range _ 48064 32 (by decide +kernel)
private theorem maximumRange48096 : Checked (rawOK sweep capLookup) 48096 48128 :=
  checked_range _ 48096 32 (by decide +kernel)
theorem maximum46 : Checked (rawOK sweep capLookup) 47104 48128 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange47104 maximumRange47136) (Sweep.Checked.join maximumRange47168 maximumRange47200)) (Sweep.Checked.join (Sweep.Checked.join maximumRange47232 maximumRange47264) (Sweep.Checked.join maximumRange47296 maximumRange47328))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange47360 maximumRange47392) (Sweep.Checked.join maximumRange47424 maximumRange47456)) (Sweep.Checked.join (Sweep.Checked.join maximumRange47488 maximumRange47520) (Sweep.Checked.join maximumRange47552 maximumRange47584)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange47616 maximumRange47648) (Sweep.Checked.join maximumRange47680 maximumRange47712)) (Sweep.Checked.join (Sweep.Checked.join maximumRange47744 maximumRange47776) (Sweep.Checked.join maximumRange47808 maximumRange47840))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange47872 maximumRange47904) (Sweep.Checked.join maximumRange47936 maximumRange47968)) (Sweep.Checked.join (Sweep.Checked.join maximumRange48000 maximumRange48032) (Sweep.Checked.join maximumRange48064 maximumRange48096)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
