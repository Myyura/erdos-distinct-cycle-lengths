module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange34816 : Checked (pieceOK sweep) 34816 34848 :=
  checked_range _ 34816 32 (by decide +kernel)
private theorem signRange34848 : Checked (pieceOK sweep) 34848 34880 :=
  checked_range _ 34848 32 (by decide +kernel)
private theorem signRange34880 : Checked (pieceOK sweep) 34880 34912 :=
  checked_range _ 34880 32 (by decide +kernel)
private theorem signRange34912 : Checked (pieceOK sweep) 34912 34944 :=
  checked_range _ 34912 32 (by decide +kernel)
private theorem signRange34944 : Checked (pieceOK sweep) 34944 34976 :=
  checked_range _ 34944 32 (by decide +kernel)
private theorem signRange34976 : Checked (pieceOK sweep) 34976 35008 :=
  checked_range _ 34976 32 (by decide +kernel)
private theorem signRange35008 : Checked (pieceOK sweep) 35008 35040 :=
  checked_range _ 35008 32 (by decide +kernel)
private theorem signRange35040 : Checked (pieceOK sweep) 35040 35072 :=
  checked_range _ 35040 32 (by decide +kernel)
private theorem signRange35072 : Checked (pieceOK sweep) 35072 35104 :=
  checked_range _ 35072 32 (by decide +kernel)
private theorem signRange35104 : Checked (pieceOK sweep) 35104 35136 :=
  checked_range _ 35104 32 (by decide +kernel)
private theorem signRange35136 : Checked (pieceOK sweep) 35136 35168 :=
  checked_range _ 35136 32 (by decide +kernel)
private theorem signRange35168 : Checked (pieceOK sweep) 35168 35200 :=
  checked_range _ 35168 32 (by decide +kernel)
private theorem signRange35200 : Checked (pieceOK sweep) 35200 35232 :=
  checked_range _ 35200 32 (by decide +kernel)
private theorem signRange35232 : Checked (pieceOK sweep) 35232 35264 :=
  checked_range _ 35232 32 (by decide +kernel)
private theorem signRange35264 : Checked (pieceOK sweep) 35264 35296 :=
  checked_range _ 35264 32 (by decide +kernel)
private theorem signRange35296 : Checked (pieceOK sweep) 35296 35328 :=
  checked_range _ 35296 32 (by decide +kernel)
private theorem signRange35328 : Checked (pieceOK sweep) 35328 35360 :=
  checked_range _ 35328 32 (by decide +kernel)
private theorem signRange35360 : Checked (pieceOK sweep) 35360 35392 :=
  checked_range _ 35360 32 (by decide +kernel)
private theorem signRange35392 : Checked (pieceOK sweep) 35392 35424 :=
  checked_range _ 35392 32 (by decide +kernel)
private theorem signRange35424 : Checked (pieceOK sweep) 35424 35456 :=
  checked_range _ 35424 32 (by decide +kernel)
private theorem signRange35456 : Checked (pieceOK sweep) 35456 35488 :=
  checked_range _ 35456 32 (by decide +kernel)
private theorem signRange35488 : Checked (pieceOK sweep) 35488 35520 :=
  checked_range _ 35488 32 (by decide +kernel)
private theorem signRange35520 : Checked (pieceOK sweep) 35520 35552 :=
  checked_range _ 35520 32 (by decide +kernel)
private theorem signRange35552 : Checked (pieceOK sweep) 35552 35584 :=
  checked_range _ 35552 32 (by decide +kernel)
private theorem signRange35584 : Checked (pieceOK sweep) 35584 35616 :=
  checked_range _ 35584 32 (by decide +kernel)
private theorem signRange35616 : Checked (pieceOK sweep) 35616 35648 :=
  checked_range _ 35616 32 (by decide +kernel)
private theorem signRange35648 : Checked (pieceOK sweep) 35648 35680 :=
  checked_range _ 35648 32 (by decide +kernel)
private theorem signRange35680 : Checked (pieceOK sweep) 35680 35712 :=
  checked_range _ 35680 32 (by decide +kernel)
private theorem signRange35712 : Checked (pieceOK sweep) 35712 35744 :=
  checked_range _ 35712 32 (by decide +kernel)
private theorem signRange35744 : Checked (pieceOK sweep) 35744 35776 :=
  checked_range _ 35744 32 (by decide +kernel)
private theorem signRange35776 : Checked (pieceOK sweep) 35776 35808 :=
  checked_range _ 35776 32 (by decide +kernel)
private theorem signRange35808 : Checked (pieceOK sweep) 35808 35840 :=
  checked_range _ 35808 32 (by decide +kernel)
theorem signBlock34 : Checked (pieceOK sweep) 34816 35840 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange34816 signRange34848) (Sweep.Checked.join signRange34880 signRange34912)) (Sweep.Checked.join (Sweep.Checked.join signRange34944 signRange34976) (Sweep.Checked.join signRange35008 signRange35040))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange35072 signRange35104) (Sweep.Checked.join signRange35136 signRange35168)) (Sweep.Checked.join (Sweep.Checked.join signRange35200 signRange35232) (Sweep.Checked.join signRange35264 signRange35296)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange35328 signRange35360) (Sweep.Checked.join signRange35392 signRange35424)) (Sweep.Checked.join (Sweep.Checked.join signRange35456 signRange35488) (Sweep.Checked.join signRange35520 signRange35552))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange35584 signRange35616) (Sweep.Checked.join signRange35648 signRange35680)) (Sweep.Checked.join (Sweep.Checked.join signRange35712 signRange35744) (Sweep.Checked.join signRange35776 signRange35808)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
