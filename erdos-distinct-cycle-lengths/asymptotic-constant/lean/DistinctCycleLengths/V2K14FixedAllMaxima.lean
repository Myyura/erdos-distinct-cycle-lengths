module
public import DistinctCycleLengths.V2K14FixMaximum00
public import DistinctCycleLengths.V2K14FixMaximum01
public import DistinctCycleLengths.V2K14FixMaximum02
public import DistinctCycleLengths.V2K14FixMaximum03
public import DistinctCycleLengths.V2K14FixMaximum04
public import DistinctCycleLengths.V2K14FixMaximum05
public import DistinctCycleLengths.V2K14FixMaximum06
public import DistinctCycleLengths.V2K14FixMaximum07
public import DistinctCycleLengths.V2K14FixMaximum08
public import DistinctCycleLengths.V2K14FixMaximum09
public import DistinctCycleLengths.V2K14FixMaximum10
public import DistinctCycleLengths.V2K14FixMaximum11
public import DistinctCycleLengths.V2K14FixMaximum12
public import DistinctCycleLengths.V2K14FixMaximum13
public import DistinctCycleLengths.V2K14FixMaximum14
public import DistinctCycleLengths.V2K14FixMaximum15
public import DistinctCycleLengths.V2K14FixMaximum16
public import DistinctCycleLengths.V2K14FixMaximum17
public import DistinctCycleLengths.V2K14FixMaximum18
public import DistinctCycleLengths.V2K14FixMaximum19
public import DistinctCycleLengths.V2K14FixMaximum20
public import DistinctCycleLengths.V2K14FixMaximum21
public import DistinctCycleLengths.V2K14FixMaximum22
public import DistinctCycleLengths.V2K14FixMaximum23
public import DistinctCycleLengths.V2K14FixMaximum24
public import DistinctCycleLengths.V2K14FixMaximum25
public import DistinctCycleLengths.V2K14FixMaximum26
public import DistinctCycleLengths.V2K14FixMaximum27
public import DistinctCycleLengths.V2K14FixMaximum28
public import DistinctCycleLengths.V2K14FixMaximum29
public import DistinctCycleLengths.V2K14FixMaximum30
public import DistinctCycleLengths.V2K14FixMaximum31
public import DistinctCycleLengths.V2K14FixMaximum32
public import DistinctCycleLengths.V2K14FixMaximum33
public import DistinctCycleLengths.V2K14FixMaximum34
public import DistinctCycleLengths.V2K14FixMaximum35
public import DistinctCycleLengths.V2K14FixMaximum36
public import DistinctCycleLengths.V2K14FixMaximum37
public import DistinctCycleLengths.V2K14FixMaximum38
public import DistinctCycleLengths.V2K14FixMaximum39
public import DistinctCycleLengths.V2K14FixMaximum40
public import DistinctCycleLengths.V2K14FixMaximum41
public import DistinctCycleLengths.V2K14FixMaximum42
public import DistinctCycleLengths.V2K14FixMaximum43
public import DistinctCycleLengths.V2K14FixMaximum44
public import DistinctCycleLengths.V2K14FixMaximum45
public import DistinctCycleLengths.V2K14FixMaximum46
public import DistinctCycleLengths.V2K14FixMaximum47

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem native_maxima (j : Nat) (h : j<49051) : rawOK sweep capLookup j :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximum0 (Sweep.Checked.join maximum1 maximum2)) (Sweep.Checked.join maximum3 (Sweep.Checked.join maximum4 maximum5))) (Sweep.Checked.join (Sweep.Checked.join maximum6 (Sweep.Checked.join maximum7 maximum8)) (Sweep.Checked.join maximum9 (Sweep.Checked.join maximum10 maximum11)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximum12 (Sweep.Checked.join maximum13 maximum14)) (Sweep.Checked.join maximum15 (Sweep.Checked.join maximum16 maximum17))) (Sweep.Checked.join (Sweep.Checked.join maximum18 (Sweep.Checked.join maximum19 maximum20)) (Sweep.Checked.join maximum21 (Sweep.Checked.join maximum22 maximum23))))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximum24 (Sweep.Checked.join maximum25 maximum26)) (Sweep.Checked.join maximum27 (Sweep.Checked.join maximum28 maximum29))) (Sweep.Checked.join (Sweep.Checked.join maximum30 (Sweep.Checked.join maximum31 maximum32)) (Sweep.Checked.join maximum33 (Sweep.Checked.join maximum34 maximum35)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximum36 (Sweep.Checked.join maximum37 maximum38)) (Sweep.Checked.join maximum39 (Sweep.Checked.join maximum40 maximum41))) (Sweep.Checked.join (Sweep.Checked.join maximum42 (Sweep.Checked.join maximum43 maximum44)) (Sweep.Checked.join maximum45 (Sweep.Checked.join maximum46 maximum47)))))) j (Nat.zero_le _) h

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
