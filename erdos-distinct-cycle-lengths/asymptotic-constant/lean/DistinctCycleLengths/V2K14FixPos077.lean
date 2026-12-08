module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange78848 : Checked (pieceOK sweep) 78848 78880 :=
  checked_range _ 78848 32 (by decide +kernel)
private theorem signRange78880 : Checked (pieceOK sweep) 78880 78912 :=
  checked_range _ 78880 32 (by decide +kernel)
private theorem signRange78912 : Checked (pieceOK sweep) 78912 78944 :=
  checked_range _ 78912 32 (by decide +kernel)
private theorem signRange78944 : Checked (pieceOK sweep) 78944 78976 :=
  checked_range _ 78944 32 (by decide +kernel)
private theorem signRange78976 : Checked (pieceOK sweep) 78976 79008 :=
  checked_range _ 78976 32 (by decide +kernel)
private theorem signRange79008 : Checked (pieceOK sweep) 79008 79040 :=
  checked_range _ 79008 32 (by decide +kernel)
private theorem signRange79040 : Checked (pieceOK sweep) 79040 79072 :=
  checked_range _ 79040 32 (by decide +kernel)
private theorem signRange79072 : Checked (pieceOK sweep) 79072 79104 :=
  checked_range _ 79072 32 (by decide +kernel)
private theorem signRange79104 : Checked (pieceOK sweep) 79104 79136 :=
  checked_range _ 79104 32 (by decide +kernel)
private theorem signRange79136 : Checked (pieceOK sweep) 79136 79168 :=
  checked_range _ 79136 32 (by decide +kernel)
private theorem signRange79168 : Checked (pieceOK sweep) 79168 79200 :=
  checked_range _ 79168 32 (by decide +kernel)
private theorem signRange79200 : Checked (pieceOK sweep) 79200 79232 :=
  checked_range _ 79200 32 (by decide +kernel)
private theorem signRange79232 : Checked (pieceOK sweep) 79232 79264 :=
  checked_range _ 79232 32 (by decide +kernel)
private theorem signRange79264 : Checked (pieceOK sweep) 79264 79296 :=
  checked_range _ 79264 32 (by decide +kernel)
private theorem signRange79296 : Checked (pieceOK sweep) 79296 79328 :=
  checked_range _ 79296 32 (by decide +kernel)
private theorem signRange79328 : Checked (pieceOK sweep) 79328 79360 :=
  checked_range _ 79328 32 (by decide +kernel)
private theorem signRange79360 : Checked (pieceOK sweep) 79360 79392 :=
  checked_range _ 79360 32 (by decide +kernel)
private theorem signRange79392 : Checked (pieceOK sweep) 79392 79424 :=
  checked_range _ 79392 32 (by decide +kernel)
private theorem signRange79424 : Checked (pieceOK sweep) 79424 79456 :=
  checked_range _ 79424 32 (by decide +kernel)
private theorem signRange79456 : Checked (pieceOK sweep) 79456 79488 :=
  checked_range _ 79456 32 (by decide +kernel)
private theorem signRange79488 : Checked (pieceOK sweep) 79488 79520 :=
  checked_range _ 79488 32 (by decide +kernel)
private theorem signRange79520 : Checked (pieceOK sweep) 79520 79552 :=
  checked_range _ 79520 32 (by decide +kernel)
private theorem signRange79552 : Checked (pieceOK sweep) 79552 79584 :=
  checked_range _ 79552 32 (by decide +kernel)
private theorem signRange79584 : Checked (pieceOK sweep) 79584 79616 :=
  checked_range _ 79584 32 (by decide +kernel)
private theorem signRange79616 : Checked (pieceOK sweep) 79616 79648 :=
  checked_range _ 79616 32 (by decide +kernel)
private theorem signRange79648 : Checked (pieceOK sweep) 79648 79680 :=
  checked_range _ 79648 32 (by decide +kernel)
private theorem signRange79680 : Checked (pieceOK sweep) 79680 79712 :=
  checked_range _ 79680 32 (by decide +kernel)
private theorem signRange79712 : Checked (pieceOK sweep) 79712 79744 :=
  checked_range _ 79712 32 (by decide +kernel)
private theorem signRange79744 : Checked (pieceOK sweep) 79744 79776 :=
  checked_range _ 79744 32 (by decide +kernel)
private theorem signRange79776 : Checked (pieceOK sweep) 79776 79808 :=
  checked_range _ 79776 32 (by decide +kernel)
private theorem signRange79808 : Checked (pieceOK sweep) 79808 79840 :=
  checked_range _ 79808 32 (by decide +kernel)
private theorem signRange79840 : Checked (pieceOK sweep) 79840 79872 :=
  checked_range _ 79840 32 (by decide +kernel)
theorem signBlock77 : Checked (pieceOK sweep) 78848 79872 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange78848 signRange78880) (Sweep.Checked.join signRange78912 signRange78944)) (Sweep.Checked.join (Sweep.Checked.join signRange78976 signRange79008) (Sweep.Checked.join signRange79040 signRange79072))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange79104 signRange79136) (Sweep.Checked.join signRange79168 signRange79200)) (Sweep.Checked.join (Sweep.Checked.join signRange79232 signRange79264) (Sweep.Checked.join signRange79296 signRange79328)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange79360 signRange79392) (Sweep.Checked.join signRange79424 signRange79456)) (Sweep.Checked.join (Sweep.Checked.join signRange79488 signRange79520) (Sweep.Checked.join signRange79552 signRange79584))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange79616 signRange79648) (Sweep.Checked.join signRange79680 signRange79712)) (Sweep.Checked.join (Sweep.Checked.join signRange79744 signRange79776) (Sweep.Checked.join signRange79808 signRange79840)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
