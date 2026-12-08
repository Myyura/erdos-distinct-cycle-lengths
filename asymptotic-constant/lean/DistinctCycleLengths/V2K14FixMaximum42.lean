module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange43008 : Checked (rawOK sweep capLookup) 43008 43040 :=
  checked_range _ 43008 32 (by decide +kernel)
private theorem maximumRange43040 : Checked (rawOK sweep capLookup) 43040 43072 :=
  checked_range _ 43040 32 (by decide +kernel)
private theorem maximumRange43072 : Checked (rawOK sweep capLookup) 43072 43104 :=
  checked_range _ 43072 32 (by decide +kernel)
private theorem maximumRange43104 : Checked (rawOK sweep capLookup) 43104 43136 :=
  checked_range _ 43104 32 (by decide +kernel)
private theorem maximumRange43136 : Checked (rawOK sweep capLookup) 43136 43168 :=
  checked_range _ 43136 32 (by decide +kernel)
private theorem maximumRange43168 : Checked (rawOK sweep capLookup) 43168 43200 :=
  checked_range _ 43168 32 (by decide +kernel)
private theorem maximumRange43200 : Checked (rawOK sweep capLookup) 43200 43232 :=
  checked_range _ 43200 32 (by decide +kernel)
private theorem maximumRange43232 : Checked (rawOK sweep capLookup) 43232 43264 :=
  checked_range _ 43232 32 (by decide +kernel)
private theorem maximumRange43264 : Checked (rawOK sweep capLookup) 43264 43296 :=
  checked_range _ 43264 32 (by decide +kernel)
private theorem maximumRange43296 : Checked (rawOK sweep capLookup) 43296 43328 :=
  checked_range _ 43296 32 (by decide +kernel)
private theorem maximumRange43328 : Checked (rawOK sweep capLookup) 43328 43360 :=
  checked_range _ 43328 32 (by decide +kernel)
private theorem maximumRange43360 : Checked (rawOK sweep capLookup) 43360 43392 :=
  checked_range _ 43360 32 (by decide +kernel)
private theorem maximumRange43392 : Checked (rawOK sweep capLookup) 43392 43424 :=
  checked_range _ 43392 32 (by decide +kernel)
private theorem maximumRange43424 : Checked (rawOK sweep capLookup) 43424 43456 :=
  checked_range _ 43424 32 (by decide +kernel)
private theorem maximumRange43456 : Checked (rawOK sweep capLookup) 43456 43488 :=
  checked_range _ 43456 32 (by decide +kernel)
private theorem maximumRange43488 : Checked (rawOK sweep capLookup) 43488 43520 :=
  checked_range _ 43488 32 (by decide +kernel)
private theorem maximumRange43520 : Checked (rawOK sweep capLookup) 43520 43552 :=
  checked_range _ 43520 32 (by decide +kernel)
private theorem maximumRange43552 : Checked (rawOK sweep capLookup) 43552 43584 :=
  checked_range _ 43552 32 (by decide +kernel)
private theorem maximumRange43584 : Checked (rawOK sweep capLookup) 43584 43616 :=
  checked_range _ 43584 32 (by decide +kernel)
private theorem maximumRange43616 : Checked (rawOK sweep capLookup) 43616 43648 :=
  checked_range _ 43616 32 (by decide +kernel)
private theorem maximumRange43648 : Checked (rawOK sweep capLookup) 43648 43680 :=
  checked_range _ 43648 32 (by decide +kernel)
private theorem maximumRange43680 : Checked (rawOK sweep capLookup) 43680 43712 :=
  checked_range _ 43680 32 (by decide +kernel)
private theorem maximumRange43712 : Checked (rawOK sweep capLookup) 43712 43744 :=
  checked_range _ 43712 32 (by decide +kernel)
private theorem maximumRange43744 : Checked (rawOK sweep capLookup) 43744 43776 :=
  checked_range _ 43744 32 (by decide +kernel)
private theorem maximumRange43776 : Checked (rawOK sweep capLookup) 43776 43808 :=
  checked_range _ 43776 32 (by decide +kernel)
private theorem maximumRange43808 : Checked (rawOK sweep capLookup) 43808 43840 :=
  checked_range _ 43808 32 (by decide +kernel)
private theorem maximumRange43840 : Checked (rawOK sweep capLookup) 43840 43872 :=
  checked_range _ 43840 32 (by decide +kernel)
private theorem maximumRange43872 : Checked (rawOK sweep capLookup) 43872 43904 :=
  checked_range _ 43872 32 (by decide +kernel)
private theorem maximumRange43904 : Checked (rawOK sweep capLookup) 43904 43936 :=
  checked_range _ 43904 32 (by decide +kernel)
private theorem maximumRange43936 : Checked (rawOK sweep capLookup) 43936 43968 :=
  checked_range _ 43936 32 (by decide +kernel)
private theorem maximumRange43968 : Checked (rawOK sweep capLookup) 43968 44000 :=
  checked_range _ 43968 32 (by decide +kernel)
private theorem maximumRange44000 : Checked (rawOK sweep capLookup) 44000 44032 :=
  checked_range _ 44000 32 (by decide +kernel)
theorem maximum42 : Checked (rawOK sweep capLookup) 43008 44032 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange43008 maximumRange43040) (Sweep.Checked.join maximumRange43072 maximumRange43104)) (Sweep.Checked.join (Sweep.Checked.join maximumRange43136 maximumRange43168) (Sweep.Checked.join maximumRange43200 maximumRange43232))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange43264 maximumRange43296) (Sweep.Checked.join maximumRange43328 maximumRange43360)) (Sweep.Checked.join (Sweep.Checked.join maximumRange43392 maximumRange43424) (Sweep.Checked.join maximumRange43456 maximumRange43488)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange43520 maximumRange43552) (Sweep.Checked.join maximumRange43584 maximumRange43616)) (Sweep.Checked.join (Sweep.Checked.join maximumRange43648 maximumRange43680) (Sweep.Checked.join maximumRange43712 maximumRange43744))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange43776 maximumRange43808) (Sweep.Checked.join maximumRange43840 maximumRange43872)) (Sweep.Checked.join (Sweep.Checked.join maximumRange43904 maximumRange43936) (Sweep.Checked.join maximumRange43968 maximumRange44000)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
