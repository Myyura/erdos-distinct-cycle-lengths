module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange74752 : Checked (pieceOK sweep) 74752 74784 :=
  checked_range _ 74752 32 (by decide +kernel)
private theorem signRange74784 : Checked (pieceOK sweep) 74784 74816 :=
  checked_range _ 74784 32 (by decide +kernel)
private theorem signRange74816 : Checked (pieceOK sweep) 74816 74848 :=
  checked_range _ 74816 32 (by decide +kernel)
private theorem signRange74848 : Checked (pieceOK sweep) 74848 74880 :=
  checked_range _ 74848 32 (by decide +kernel)
private theorem signRange74880 : Checked (pieceOK sweep) 74880 74912 :=
  checked_range _ 74880 32 (by decide +kernel)
private theorem signRange74912 : Checked (pieceOK sweep) 74912 74944 :=
  checked_range _ 74912 32 (by decide +kernel)
private theorem signRange74944 : Checked (pieceOK sweep) 74944 74976 :=
  checked_range _ 74944 32 (by decide +kernel)
private theorem signRange74976 : Checked (pieceOK sweep) 74976 75008 :=
  checked_range _ 74976 32 (by decide +kernel)
private theorem signRange75008 : Checked (pieceOK sweep) 75008 75040 :=
  checked_range _ 75008 32 (by decide +kernel)
private theorem signRange75040 : Checked (pieceOK sweep) 75040 75072 :=
  checked_range _ 75040 32 (by decide +kernel)
private theorem signRange75072 : Checked (pieceOK sweep) 75072 75104 :=
  checked_range _ 75072 32 (by decide +kernel)
private theorem signRange75104 : Checked (pieceOK sweep) 75104 75136 :=
  checked_range _ 75104 32 (by decide +kernel)
private theorem signRange75136 : Checked (pieceOK sweep) 75136 75168 :=
  checked_range _ 75136 32 (by decide +kernel)
private theorem signRange75168 : Checked (pieceOK sweep) 75168 75200 :=
  checked_range _ 75168 32 (by decide +kernel)
private theorem signRange75200 : Checked (pieceOK sweep) 75200 75232 :=
  checked_range _ 75200 32 (by decide +kernel)
private theorem signRange75232 : Checked (pieceOK sweep) 75232 75264 :=
  checked_range _ 75232 32 (by decide +kernel)
private theorem signRange75264 : Checked (pieceOK sweep) 75264 75296 :=
  checked_range _ 75264 32 (by decide +kernel)
private theorem signRange75296 : Checked (pieceOK sweep) 75296 75328 :=
  checked_range _ 75296 32 (by decide +kernel)
private theorem signRange75328 : Checked (pieceOK sweep) 75328 75360 :=
  checked_range _ 75328 32 (by decide +kernel)
private theorem signRange75360 : Checked (pieceOK sweep) 75360 75392 :=
  checked_range _ 75360 32 (by decide +kernel)
private theorem signRange75392 : Checked (pieceOK sweep) 75392 75424 :=
  checked_range _ 75392 32 (by decide +kernel)
private theorem signRange75424 : Checked (pieceOK sweep) 75424 75456 :=
  checked_range _ 75424 32 (by decide +kernel)
private theorem signRange75456 : Checked (pieceOK sweep) 75456 75488 :=
  checked_range _ 75456 32 (by decide +kernel)
private theorem signRange75488 : Checked (pieceOK sweep) 75488 75520 :=
  checked_range _ 75488 32 (by decide +kernel)
private theorem signRange75520 : Checked (pieceOK sweep) 75520 75552 :=
  checked_range _ 75520 32 (by decide +kernel)
private theorem signRange75552 : Checked (pieceOK sweep) 75552 75584 :=
  checked_range _ 75552 32 (by decide +kernel)
private theorem signRange75584 : Checked (pieceOK sweep) 75584 75616 :=
  checked_range _ 75584 32 (by decide +kernel)
private theorem signRange75616 : Checked (pieceOK sweep) 75616 75648 :=
  checked_range _ 75616 32 (by decide +kernel)
private theorem signRange75648 : Checked (pieceOK sweep) 75648 75680 :=
  checked_range _ 75648 32 (by decide +kernel)
private theorem signRange75680 : Checked (pieceOK sweep) 75680 75712 :=
  checked_range _ 75680 32 (by decide +kernel)
private theorem signRange75712 : Checked (pieceOK sweep) 75712 75744 :=
  checked_range _ 75712 32 (by decide +kernel)
private theorem signRange75744 : Checked (pieceOK sweep) 75744 75776 :=
  checked_range _ 75744 32 (by decide +kernel)
theorem signBlock73 : Checked (pieceOK sweep) 74752 75776 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange74752 signRange74784) (Sweep.Checked.join signRange74816 signRange74848)) (Sweep.Checked.join (Sweep.Checked.join signRange74880 signRange74912) (Sweep.Checked.join signRange74944 signRange74976))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange75008 signRange75040) (Sweep.Checked.join signRange75072 signRange75104)) (Sweep.Checked.join (Sweep.Checked.join signRange75136 signRange75168) (Sweep.Checked.join signRange75200 signRange75232)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange75264 signRange75296) (Sweep.Checked.join signRange75328 signRange75360)) (Sweep.Checked.join (Sweep.Checked.join signRange75392 signRange75424) (Sweep.Checked.join signRange75456 signRange75488))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange75520 signRange75552) (Sweep.Checked.join signRange75584 signRange75616)) (Sweep.Checked.join (Sweep.Checked.join signRange75648 signRange75680) (Sweep.Checked.join signRange75712 signRange75744)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
