module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange90112 : Checked (pieceOK sweep) 90112 90144 :=
  checked_range _ 90112 32 (by decide +kernel)
private theorem signRange90144 : Checked (pieceOK sweep) 90144 90176 :=
  checked_range _ 90144 32 (by decide +kernel)
private theorem signRange90176 : Checked (pieceOK sweep) 90176 90208 :=
  checked_range _ 90176 32 (by decide +kernel)
private theorem signRange90208 : Checked (pieceOK sweep) 90208 90240 :=
  checked_range _ 90208 32 (by decide +kernel)
private theorem signRange90240 : Checked (pieceOK sweep) 90240 90272 :=
  checked_range _ 90240 32 (by decide +kernel)
private theorem signRange90272 : Checked (pieceOK sweep) 90272 90304 :=
  checked_range _ 90272 32 (by decide +kernel)
private theorem signRange90304 : Checked (pieceOK sweep) 90304 90336 :=
  checked_range _ 90304 32 (by decide +kernel)
private theorem signRange90336 : Checked (pieceOK sweep) 90336 90368 :=
  checked_range _ 90336 32 (by decide +kernel)
private theorem signRange90368 : Checked (pieceOK sweep) 90368 90400 :=
  checked_range _ 90368 32 (by decide +kernel)
private theorem signRange90400 : Checked (pieceOK sweep) 90400 90432 :=
  checked_range _ 90400 32 (by decide +kernel)
private theorem signRange90432 : Checked (pieceOK sweep) 90432 90464 :=
  checked_range _ 90432 32 (by decide +kernel)
private theorem signRange90464 : Checked (pieceOK sweep) 90464 90496 :=
  checked_range _ 90464 32 (by decide +kernel)
private theorem signRange90496 : Checked (pieceOK sweep) 90496 90528 :=
  checked_range _ 90496 32 (by decide +kernel)
private theorem signRange90528 : Checked (pieceOK sweep) 90528 90560 :=
  checked_range _ 90528 32 (by decide +kernel)
private theorem signRange90560 : Checked (pieceOK sweep) 90560 90592 :=
  checked_range _ 90560 32 (by decide +kernel)
private theorem signRange90592 : Checked (pieceOK sweep) 90592 90624 :=
  checked_range _ 90592 32 (by decide +kernel)
private theorem signRange90624 : Checked (pieceOK sweep) 90624 90656 :=
  checked_range _ 90624 32 (by decide +kernel)
private theorem signRange90656 : Checked (pieceOK sweep) 90656 90688 :=
  checked_range _ 90656 32 (by decide +kernel)
private theorem signRange90688 : Checked (pieceOK sweep) 90688 90720 :=
  checked_range _ 90688 32 (by decide +kernel)
private theorem signRange90720 : Checked (pieceOK sweep) 90720 90752 :=
  checked_range _ 90720 32 (by decide +kernel)
private theorem signRange90752 : Checked (pieceOK sweep) 90752 90784 :=
  checked_range _ 90752 32 (by decide +kernel)
private theorem signRange90784 : Checked (pieceOK sweep) 90784 90816 :=
  checked_range _ 90784 32 (by decide +kernel)
private theorem signRange90816 : Checked (pieceOK sweep) 90816 90848 :=
  checked_range _ 90816 32 (by decide +kernel)
private theorem signRange90848 : Checked (pieceOK sweep) 90848 90880 :=
  checked_range _ 90848 32 (by decide +kernel)
private theorem signRange90880 : Checked (pieceOK sweep) 90880 90912 :=
  checked_range _ 90880 32 (by decide +kernel)
private theorem signRange90912 : Checked (pieceOK sweep) 90912 90944 :=
  checked_range _ 90912 32 (by decide +kernel)
private theorem signRange90944 : Checked (pieceOK sweep) 90944 90976 :=
  checked_range _ 90944 32 (by decide +kernel)
private theorem signRange90976 : Checked (pieceOK sweep) 90976 91008 :=
  checked_range _ 90976 32 (by decide +kernel)
private theorem signRange91008 : Checked (pieceOK sweep) 91008 91040 :=
  checked_range _ 91008 32 (by decide +kernel)
private theorem signRange91040 : Checked (pieceOK sweep) 91040 91072 :=
  checked_range _ 91040 32 (by decide +kernel)
private theorem signRange91072 : Checked (pieceOK sweep) 91072 91104 :=
  checked_range _ 91072 32 (by decide +kernel)
private theorem signRange91104 : Checked (pieceOK sweep) 91104 91136 :=
  checked_range _ 91104 32 (by decide +kernel)
theorem signBlock88 : Checked (pieceOK sweep) 90112 91136 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange90112 signRange90144) (Sweep.Checked.join signRange90176 signRange90208)) (Sweep.Checked.join (Sweep.Checked.join signRange90240 signRange90272) (Sweep.Checked.join signRange90304 signRange90336))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange90368 signRange90400) (Sweep.Checked.join signRange90432 signRange90464)) (Sweep.Checked.join (Sweep.Checked.join signRange90496 signRange90528) (Sweep.Checked.join signRange90560 signRange90592)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange90624 signRange90656) (Sweep.Checked.join signRange90688 signRange90720)) (Sweep.Checked.join (Sweep.Checked.join signRange90752 signRange90784) (Sweep.Checked.join signRange90816 signRange90848))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange90880 signRange90912) (Sweep.Checked.join signRange90944 signRange90976)) (Sweep.Checked.join (Sweep.Checked.join signRange91008 signRange91040) (Sweep.Checked.join signRange91072 signRange91104)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
