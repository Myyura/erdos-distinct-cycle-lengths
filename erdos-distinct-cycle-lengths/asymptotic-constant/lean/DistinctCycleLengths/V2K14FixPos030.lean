module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange30720 : Checked (pieceOK sweep) 30720 30752 :=
  checked_range _ 30720 32 (by decide +kernel)
private theorem signRange30752 : Checked (pieceOK sweep) 30752 30784 :=
  checked_range _ 30752 32 (by decide +kernel)
private theorem signRange30784 : Checked (pieceOK sweep) 30784 30816 :=
  checked_range _ 30784 32 (by decide +kernel)
private theorem signRange30816 : Checked (pieceOK sweep) 30816 30848 :=
  checked_range _ 30816 32 (by decide +kernel)
private theorem signRange30848 : Checked (pieceOK sweep) 30848 30880 :=
  checked_range _ 30848 32 (by decide +kernel)
private theorem signRange30880 : Checked (pieceOK sweep) 30880 30912 :=
  checked_range _ 30880 32 (by decide +kernel)
private theorem signRange30912 : Checked (pieceOK sweep) 30912 30944 :=
  checked_range _ 30912 32 (by decide +kernel)
private theorem signRange30944 : Checked (pieceOK sweep) 30944 30976 :=
  checked_range _ 30944 32 (by decide +kernel)
private theorem signRange30976 : Checked (pieceOK sweep) 30976 31008 :=
  checked_range _ 30976 32 (by decide +kernel)
private theorem signRange31008 : Checked (pieceOK sweep) 31008 31040 :=
  checked_range _ 31008 32 (by decide +kernel)
private theorem signRange31040 : Checked (pieceOK sweep) 31040 31072 :=
  checked_range _ 31040 32 (by decide +kernel)
private theorem signRange31072 : Checked (pieceOK sweep) 31072 31104 :=
  checked_range _ 31072 32 (by decide +kernel)
private theorem signRange31104 : Checked (pieceOK sweep) 31104 31136 :=
  checked_range _ 31104 32 (by decide +kernel)
private theorem signRange31136 : Checked (pieceOK sweep) 31136 31168 :=
  checked_range _ 31136 32 (by decide +kernel)
private theorem signRange31168 : Checked (pieceOK sweep) 31168 31200 :=
  checked_range _ 31168 32 (by decide +kernel)
private theorem signRange31200 : Checked (pieceOK sweep) 31200 31232 :=
  checked_range _ 31200 32 (by decide +kernel)
private theorem signRange31232 : Checked (pieceOK sweep) 31232 31264 :=
  checked_range _ 31232 32 (by decide +kernel)
private theorem signRange31264 : Checked (pieceOK sweep) 31264 31296 :=
  checked_range _ 31264 32 (by decide +kernel)
private theorem signRange31296 : Checked (pieceOK sweep) 31296 31328 :=
  checked_range _ 31296 32 (by decide +kernel)
private theorem signRange31328 : Checked (pieceOK sweep) 31328 31360 :=
  checked_range _ 31328 32 (by decide +kernel)
private theorem signRange31360 : Checked (pieceOK sweep) 31360 31392 :=
  checked_range _ 31360 32 (by decide +kernel)
private theorem signRange31392 : Checked (pieceOK sweep) 31392 31424 :=
  checked_range _ 31392 32 (by decide +kernel)
private theorem signRange31424 : Checked (pieceOK sweep) 31424 31456 :=
  checked_range _ 31424 32 (by decide +kernel)
private theorem signRange31456 : Checked (pieceOK sweep) 31456 31488 :=
  checked_range _ 31456 32 (by decide +kernel)
private theorem signRange31488 : Checked (pieceOK sweep) 31488 31520 :=
  checked_range _ 31488 32 (by decide +kernel)
private theorem signRange31520 : Checked (pieceOK sweep) 31520 31552 :=
  checked_range _ 31520 32 (by decide +kernel)
private theorem signRange31552 : Checked (pieceOK sweep) 31552 31584 :=
  checked_range _ 31552 32 (by decide +kernel)
private theorem signRange31584 : Checked (pieceOK sweep) 31584 31616 :=
  checked_range _ 31584 32 (by decide +kernel)
private theorem signRange31616 : Checked (pieceOK sweep) 31616 31648 :=
  checked_range _ 31616 32 (by decide +kernel)
private theorem signRange31648 : Checked (pieceOK sweep) 31648 31680 :=
  checked_range _ 31648 32 (by decide +kernel)
private theorem signRange31680 : Checked (pieceOK sweep) 31680 31712 :=
  checked_range _ 31680 32 (by decide +kernel)
private theorem signRange31712 : Checked (pieceOK sweep) 31712 31744 :=
  checked_range _ 31712 32 (by decide +kernel)
theorem signBlock30 : Checked (pieceOK sweep) 30720 31744 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange30720 signRange30752) (Sweep.Checked.join signRange30784 signRange30816)) (Sweep.Checked.join (Sweep.Checked.join signRange30848 signRange30880) (Sweep.Checked.join signRange30912 signRange30944))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange30976 signRange31008) (Sweep.Checked.join signRange31040 signRange31072)) (Sweep.Checked.join (Sweep.Checked.join signRange31104 signRange31136) (Sweep.Checked.join signRange31168 signRange31200)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange31232 signRange31264) (Sweep.Checked.join signRange31296 signRange31328)) (Sweep.Checked.join (Sweep.Checked.join signRange31360 signRange31392) (Sweep.Checked.join signRange31424 signRange31456))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange31488 signRange31520) (Sweep.Checked.join signRange31552 signRange31584)) (Sweep.Checked.join (Sweep.Checked.join signRange31616 signRange31648) (Sweep.Checked.join signRange31680 signRange31712)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
