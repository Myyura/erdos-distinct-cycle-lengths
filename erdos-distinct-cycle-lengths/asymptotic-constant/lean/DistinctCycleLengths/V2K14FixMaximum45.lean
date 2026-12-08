module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange46080 : Checked (rawOK sweep capLookup) 46080 46112 :=
  checked_range _ 46080 32 (by decide +kernel)
private theorem maximumRange46112 : Checked (rawOK sweep capLookup) 46112 46144 :=
  checked_range _ 46112 32 (by decide +kernel)
private theorem maximumRange46144 : Checked (rawOK sweep capLookup) 46144 46176 :=
  checked_range _ 46144 32 (by decide +kernel)
private theorem maximumRange46176 : Checked (rawOK sweep capLookup) 46176 46208 :=
  checked_range _ 46176 32 (by decide +kernel)
private theorem maximumRange46208 : Checked (rawOK sweep capLookup) 46208 46240 :=
  checked_range _ 46208 32 (by decide +kernel)
private theorem maximumRange46240 : Checked (rawOK sweep capLookup) 46240 46272 :=
  checked_range _ 46240 32 (by decide +kernel)
private theorem maximumRange46272 : Checked (rawOK sweep capLookup) 46272 46304 :=
  checked_range _ 46272 32 (by decide +kernel)
private theorem maximumRange46304 : Checked (rawOK sweep capLookup) 46304 46336 :=
  checked_range _ 46304 32 (by decide +kernel)
private theorem maximumRange46336 : Checked (rawOK sweep capLookup) 46336 46368 :=
  checked_range _ 46336 32 (by decide +kernel)
private theorem maximumRange46368 : Checked (rawOK sweep capLookup) 46368 46400 :=
  checked_range _ 46368 32 (by decide +kernel)
private theorem maximumRange46400 : Checked (rawOK sweep capLookup) 46400 46432 :=
  checked_range _ 46400 32 (by decide +kernel)
private theorem maximumRange46432 : Checked (rawOK sweep capLookup) 46432 46464 :=
  checked_range _ 46432 32 (by decide +kernel)
private theorem maximumRange46464 : Checked (rawOK sweep capLookup) 46464 46496 :=
  checked_range _ 46464 32 (by decide +kernel)
private theorem maximumRange46496 : Checked (rawOK sweep capLookup) 46496 46528 :=
  checked_range _ 46496 32 (by decide +kernel)
private theorem maximumRange46528 : Checked (rawOK sweep capLookup) 46528 46560 :=
  checked_range _ 46528 32 (by decide +kernel)
private theorem maximumRange46560 : Checked (rawOK sweep capLookup) 46560 46592 :=
  checked_range _ 46560 32 (by decide +kernel)
private theorem maximumRange46592 : Checked (rawOK sweep capLookup) 46592 46624 :=
  checked_range _ 46592 32 (by decide +kernel)
private theorem maximumRange46624 : Checked (rawOK sweep capLookup) 46624 46656 :=
  checked_range _ 46624 32 (by decide +kernel)
private theorem maximumRange46656 : Checked (rawOK sweep capLookup) 46656 46688 :=
  checked_range _ 46656 32 (by decide +kernel)
private theorem maximumRange46688 : Checked (rawOK sweep capLookup) 46688 46720 :=
  checked_range _ 46688 32 (by decide +kernel)
private theorem maximumRange46720 : Checked (rawOK sweep capLookup) 46720 46752 :=
  checked_range _ 46720 32 (by decide +kernel)
private theorem maximumRange46752 : Checked (rawOK sweep capLookup) 46752 46784 :=
  checked_range _ 46752 32 (by decide +kernel)
private theorem maximumRange46784 : Checked (rawOK sweep capLookup) 46784 46816 :=
  checked_range _ 46784 32 (by decide +kernel)
private theorem maximumRange46816 : Checked (rawOK sweep capLookup) 46816 46848 :=
  checked_range _ 46816 32 (by decide +kernel)
private theorem maximumRange46848 : Checked (rawOK sweep capLookup) 46848 46880 :=
  checked_range _ 46848 32 (by decide +kernel)
private theorem maximumRange46880 : Checked (rawOK sweep capLookup) 46880 46912 :=
  checked_range _ 46880 32 (by decide +kernel)
private theorem maximumRange46912 : Checked (rawOK sweep capLookup) 46912 46944 :=
  checked_range _ 46912 32 (by decide +kernel)
private theorem maximumRange46944 : Checked (rawOK sweep capLookup) 46944 46976 :=
  checked_range _ 46944 32 (by decide +kernel)
private theorem maximumRange46976 : Checked (rawOK sweep capLookup) 46976 47008 :=
  checked_range _ 46976 32 (by decide +kernel)
private theorem maximumRange47008 : Checked (rawOK sweep capLookup) 47008 47040 :=
  checked_range _ 47008 32 (by decide +kernel)
private theorem maximumRange47040 : Checked (rawOK sweep capLookup) 47040 47072 :=
  checked_range _ 47040 32 (by decide +kernel)
private theorem maximumRange47072 : Checked (rawOK sweep capLookup) 47072 47104 :=
  checked_range _ 47072 32 (by decide +kernel)
theorem maximum45 : Checked (rawOK sweep capLookup) 46080 47104 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange46080 maximumRange46112) (Sweep.Checked.join maximumRange46144 maximumRange46176)) (Sweep.Checked.join (Sweep.Checked.join maximumRange46208 maximumRange46240) (Sweep.Checked.join maximumRange46272 maximumRange46304))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange46336 maximumRange46368) (Sweep.Checked.join maximumRange46400 maximumRange46432)) (Sweep.Checked.join (Sweep.Checked.join maximumRange46464 maximumRange46496) (Sweep.Checked.join maximumRange46528 maximumRange46560)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange46592 maximumRange46624) (Sweep.Checked.join maximumRange46656 maximumRange46688)) (Sweep.Checked.join (Sweep.Checked.join maximumRange46720 maximumRange46752) (Sweep.Checked.join maximumRange46784 maximumRange46816))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange46848 maximumRange46880) (Sweep.Checked.join maximumRange46912 maximumRange46944)) (Sweep.Checked.join (Sweep.Checked.join maximumRange46976 maximumRange47008) (Sweep.Checked.join maximumRange47040 maximumRange47072)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
