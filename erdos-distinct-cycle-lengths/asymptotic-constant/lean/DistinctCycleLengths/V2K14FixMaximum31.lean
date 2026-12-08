module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange31744 : Checked (rawOK sweep capLookup) 31744 31776 :=
  checked_range _ 31744 32 (by decide +kernel)
private theorem maximumRange31776 : Checked (rawOK sweep capLookup) 31776 31808 :=
  checked_range _ 31776 32 (by decide +kernel)
private theorem maximumRange31808 : Checked (rawOK sweep capLookup) 31808 31840 :=
  checked_range _ 31808 32 (by decide +kernel)
private theorem maximumRange31840 : Checked (rawOK sweep capLookup) 31840 31872 :=
  checked_range _ 31840 32 (by decide +kernel)
private theorem maximumRange31872 : Checked (rawOK sweep capLookup) 31872 31904 :=
  checked_range _ 31872 32 (by decide +kernel)
private theorem maximumRange31904 : Checked (rawOK sweep capLookup) 31904 31936 :=
  checked_range _ 31904 32 (by decide +kernel)
private theorem maximumRange31936 : Checked (rawOK sweep capLookup) 31936 31968 :=
  checked_range _ 31936 32 (by decide +kernel)
private theorem maximumRange31968 : Checked (rawOK sweep capLookup) 31968 32000 :=
  checked_range _ 31968 32 (by decide +kernel)
private theorem maximumRange32000 : Checked (rawOK sweep capLookup) 32000 32032 :=
  checked_range _ 32000 32 (by decide +kernel)
private theorem maximumRange32032 : Checked (rawOK sweep capLookup) 32032 32064 :=
  checked_range _ 32032 32 (by decide +kernel)
private theorem maximumRange32064 : Checked (rawOK sweep capLookup) 32064 32096 :=
  checked_range _ 32064 32 (by decide +kernel)
private theorem maximumRange32096 : Checked (rawOK sweep capLookup) 32096 32128 :=
  checked_range _ 32096 32 (by decide +kernel)
private theorem maximumRange32128 : Checked (rawOK sweep capLookup) 32128 32160 :=
  checked_range _ 32128 32 (by decide +kernel)
private theorem maximumRange32160 : Checked (rawOK sweep capLookup) 32160 32192 :=
  checked_range _ 32160 32 (by decide +kernel)
private theorem maximumRange32192 : Checked (rawOK sweep capLookup) 32192 32224 :=
  checked_range _ 32192 32 (by decide +kernel)
private theorem maximumRange32224 : Checked (rawOK sweep capLookup) 32224 32256 :=
  checked_range _ 32224 32 (by decide +kernel)
private theorem maximumRange32256 : Checked (rawOK sweep capLookup) 32256 32288 :=
  checked_range _ 32256 32 (by decide +kernel)
private theorem maximumRange32288 : Checked (rawOK sweep capLookup) 32288 32320 :=
  checked_range _ 32288 32 (by decide +kernel)
private theorem maximumRange32320 : Checked (rawOK sweep capLookup) 32320 32352 :=
  checked_range _ 32320 32 (by decide +kernel)
private theorem maximumRange32352 : Checked (rawOK sweep capLookup) 32352 32384 :=
  checked_range _ 32352 32 (by decide +kernel)
private theorem maximumRange32384 : Checked (rawOK sweep capLookup) 32384 32416 :=
  checked_range _ 32384 32 (by decide +kernel)
private theorem maximumRange32416 : Checked (rawOK sweep capLookup) 32416 32448 :=
  checked_range _ 32416 32 (by decide +kernel)
private theorem maximumRange32448 : Checked (rawOK sweep capLookup) 32448 32480 :=
  checked_range _ 32448 32 (by decide +kernel)
private theorem maximumRange32480 : Checked (rawOK sweep capLookup) 32480 32512 :=
  checked_range _ 32480 32 (by decide +kernel)
private theorem maximumRange32512 : Checked (rawOK sweep capLookup) 32512 32544 :=
  checked_range _ 32512 32 (by decide +kernel)
private theorem maximumRange32544 : Checked (rawOK sweep capLookup) 32544 32576 :=
  checked_range _ 32544 32 (by decide +kernel)
private theorem maximumRange32576 : Checked (rawOK sweep capLookup) 32576 32608 :=
  checked_range _ 32576 32 (by decide +kernel)
private theorem maximumRange32608 : Checked (rawOK sweep capLookup) 32608 32640 :=
  checked_range _ 32608 32 (by decide +kernel)
private theorem maximumRange32640 : Checked (rawOK sweep capLookup) 32640 32672 :=
  checked_range _ 32640 32 (by decide +kernel)
private theorem maximumRange32672 : Checked (rawOK sweep capLookup) 32672 32704 :=
  checked_range _ 32672 32 (by decide +kernel)
private theorem maximumRange32704 : Checked (rawOK sweep capLookup) 32704 32736 :=
  checked_range _ 32704 32 (by decide +kernel)
private theorem maximumRange32736 : Checked (rawOK sweep capLookup) 32736 32768 :=
  checked_range _ 32736 32 (by decide +kernel)
theorem maximum31 : Checked (rawOK sweep capLookup) 31744 32768 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange31744 maximumRange31776) (Sweep.Checked.join maximumRange31808 maximumRange31840)) (Sweep.Checked.join (Sweep.Checked.join maximumRange31872 maximumRange31904) (Sweep.Checked.join maximumRange31936 maximumRange31968))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange32000 maximumRange32032) (Sweep.Checked.join maximumRange32064 maximumRange32096)) (Sweep.Checked.join (Sweep.Checked.join maximumRange32128 maximumRange32160) (Sweep.Checked.join maximumRange32192 maximumRange32224)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange32256 maximumRange32288) (Sweep.Checked.join maximumRange32320 maximumRange32352)) (Sweep.Checked.join (Sweep.Checked.join maximumRange32384 maximumRange32416) (Sweep.Checked.join maximumRange32448 maximumRange32480))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange32512 maximumRange32544) (Sweep.Checked.join maximumRange32576 maximumRange32608)) (Sweep.Checked.join (Sweep.Checked.join maximumRange32640 maximumRange32672) (Sweep.Checked.join maximumRange32704 maximumRange32736)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
