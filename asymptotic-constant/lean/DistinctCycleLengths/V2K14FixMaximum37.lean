module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange37888 : Checked (rawOK sweep capLookup) 37888 37920 :=
  checked_range _ 37888 32 (by decide +kernel)
private theorem maximumRange37920 : Checked (rawOK sweep capLookup) 37920 37952 :=
  checked_range _ 37920 32 (by decide +kernel)
private theorem maximumRange37952 : Checked (rawOK sweep capLookup) 37952 37984 :=
  checked_range _ 37952 32 (by decide +kernel)
private theorem maximumRange37984 : Checked (rawOK sweep capLookup) 37984 38016 :=
  checked_range _ 37984 32 (by decide +kernel)
private theorem maximumRange38016 : Checked (rawOK sweep capLookup) 38016 38048 :=
  checked_range _ 38016 32 (by decide +kernel)
private theorem maximumRange38048 : Checked (rawOK sweep capLookup) 38048 38080 :=
  checked_range _ 38048 32 (by decide +kernel)
private theorem maximumRange38080 : Checked (rawOK sweep capLookup) 38080 38112 :=
  checked_range _ 38080 32 (by decide +kernel)
private theorem maximumRange38112 : Checked (rawOK sweep capLookup) 38112 38144 :=
  checked_range _ 38112 32 (by decide +kernel)
private theorem maximumRange38144 : Checked (rawOK sweep capLookup) 38144 38176 :=
  checked_range _ 38144 32 (by decide +kernel)
private theorem maximumRange38176 : Checked (rawOK sweep capLookup) 38176 38208 :=
  checked_range _ 38176 32 (by decide +kernel)
private theorem maximumRange38208 : Checked (rawOK sweep capLookup) 38208 38240 :=
  checked_range _ 38208 32 (by decide +kernel)
private theorem maximumRange38240 : Checked (rawOK sweep capLookup) 38240 38272 :=
  checked_range _ 38240 32 (by decide +kernel)
private theorem maximumRange38272 : Checked (rawOK sweep capLookup) 38272 38304 :=
  checked_range _ 38272 32 (by decide +kernel)
private theorem maximumRange38304 : Checked (rawOK sweep capLookup) 38304 38336 :=
  checked_range _ 38304 32 (by decide +kernel)
private theorem maximumRange38336 : Checked (rawOK sweep capLookup) 38336 38368 :=
  checked_range _ 38336 32 (by decide +kernel)
private theorem maximumRange38368 : Checked (rawOK sweep capLookup) 38368 38400 :=
  checked_range _ 38368 32 (by decide +kernel)
private theorem maximumRange38400 : Checked (rawOK sweep capLookup) 38400 38432 :=
  checked_range _ 38400 32 (by decide +kernel)
private theorem maximumRange38432 : Checked (rawOK sweep capLookup) 38432 38464 :=
  checked_range _ 38432 32 (by decide +kernel)
private theorem maximumRange38464 : Checked (rawOK sweep capLookup) 38464 38496 :=
  checked_range _ 38464 32 (by decide +kernel)
private theorem maximumRange38496 : Checked (rawOK sweep capLookup) 38496 38528 :=
  checked_range _ 38496 32 (by decide +kernel)
private theorem maximumRange38528 : Checked (rawOK sweep capLookup) 38528 38560 :=
  checked_range _ 38528 32 (by decide +kernel)
private theorem maximumRange38560 : Checked (rawOK sweep capLookup) 38560 38592 :=
  checked_range _ 38560 32 (by decide +kernel)
private theorem maximumRange38592 : Checked (rawOK sweep capLookup) 38592 38624 :=
  checked_range _ 38592 32 (by decide +kernel)
private theorem maximumRange38624 : Checked (rawOK sweep capLookup) 38624 38656 :=
  checked_range _ 38624 32 (by decide +kernel)
private theorem maximumRange38656 : Checked (rawOK sweep capLookup) 38656 38688 :=
  checked_range _ 38656 32 (by decide +kernel)
private theorem maximumRange38688 : Checked (rawOK sweep capLookup) 38688 38720 :=
  checked_range _ 38688 32 (by decide +kernel)
private theorem maximumRange38720 : Checked (rawOK sweep capLookup) 38720 38752 :=
  checked_range _ 38720 32 (by decide +kernel)
private theorem maximumRange38752 : Checked (rawOK sweep capLookup) 38752 38784 :=
  checked_range _ 38752 32 (by decide +kernel)
private theorem maximumRange38784 : Checked (rawOK sweep capLookup) 38784 38816 :=
  checked_range _ 38784 32 (by decide +kernel)
private theorem maximumRange38816 : Checked (rawOK sweep capLookup) 38816 38848 :=
  checked_range _ 38816 32 (by decide +kernel)
private theorem maximumRange38848 : Checked (rawOK sweep capLookup) 38848 38880 :=
  checked_range _ 38848 32 (by decide +kernel)
private theorem maximumRange38880 : Checked (rawOK sweep capLookup) 38880 38912 :=
  checked_range _ 38880 32 (by decide +kernel)
theorem maximum37 : Checked (rawOK sweep capLookup) 37888 38912 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange37888 maximumRange37920) (Sweep.Checked.join maximumRange37952 maximumRange37984)) (Sweep.Checked.join (Sweep.Checked.join maximumRange38016 maximumRange38048) (Sweep.Checked.join maximumRange38080 maximumRange38112))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange38144 maximumRange38176) (Sweep.Checked.join maximumRange38208 maximumRange38240)) (Sweep.Checked.join (Sweep.Checked.join maximumRange38272 maximumRange38304) (Sweep.Checked.join maximumRange38336 maximumRange38368)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange38400 maximumRange38432) (Sweep.Checked.join maximumRange38464 maximumRange38496)) (Sweep.Checked.join (Sweep.Checked.join maximumRange38528 maximumRange38560) (Sweep.Checked.join maximumRange38592 maximumRange38624))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange38656 maximumRange38688) (Sweep.Checked.join maximumRange38720 maximumRange38752)) (Sweep.Checked.join (Sweep.Checked.join maximumRange38784 maximumRange38816) (Sweep.Checked.join maximumRange38848 maximumRange38880)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
