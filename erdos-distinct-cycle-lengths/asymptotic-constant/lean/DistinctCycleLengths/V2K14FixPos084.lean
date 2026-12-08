module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange86016 : Checked (pieceOK sweep) 86016 86048 :=
  checked_range _ 86016 32 (by decide +kernel)
private theorem signRange86048 : Checked (pieceOK sweep) 86048 86080 :=
  checked_range _ 86048 32 (by decide +kernel)
private theorem signRange86080 : Checked (pieceOK sweep) 86080 86112 :=
  checked_range _ 86080 32 (by decide +kernel)
private theorem signRange86112 : Checked (pieceOK sweep) 86112 86144 :=
  checked_range _ 86112 32 (by decide +kernel)
private theorem signRange86144 : Checked (pieceOK sweep) 86144 86176 :=
  checked_range _ 86144 32 (by decide +kernel)
private theorem signRange86176 : Checked (pieceOK sweep) 86176 86208 :=
  checked_range _ 86176 32 (by decide +kernel)
private theorem signRange86208 : Checked (pieceOK sweep) 86208 86240 :=
  checked_range _ 86208 32 (by decide +kernel)
private theorem signRange86240 : Checked (pieceOK sweep) 86240 86272 :=
  checked_range _ 86240 32 (by decide +kernel)
private theorem signRange86272 : Checked (pieceOK sweep) 86272 86304 :=
  checked_range _ 86272 32 (by decide +kernel)
private theorem signRange86304 : Checked (pieceOK sweep) 86304 86336 :=
  checked_range _ 86304 32 (by decide +kernel)
private theorem signRange86336 : Checked (pieceOK sweep) 86336 86368 :=
  checked_range _ 86336 32 (by decide +kernel)
private theorem signRange86368 : Checked (pieceOK sweep) 86368 86400 :=
  checked_range _ 86368 32 (by decide +kernel)
private theorem signRange86400 : Checked (pieceOK sweep) 86400 86432 :=
  checked_range _ 86400 32 (by decide +kernel)
private theorem signRange86432 : Checked (pieceOK sweep) 86432 86464 :=
  checked_range _ 86432 32 (by decide +kernel)
private theorem signRange86464 : Checked (pieceOK sweep) 86464 86496 :=
  checked_range _ 86464 32 (by decide +kernel)
private theorem signRange86496 : Checked (pieceOK sweep) 86496 86528 :=
  checked_range _ 86496 32 (by decide +kernel)
private theorem signRange86528 : Checked (pieceOK sweep) 86528 86560 :=
  checked_range _ 86528 32 (by decide +kernel)
private theorem signRange86560 : Checked (pieceOK sweep) 86560 86592 :=
  checked_range _ 86560 32 (by decide +kernel)
private theorem signRange86592 : Checked (pieceOK sweep) 86592 86624 :=
  checked_range _ 86592 32 (by decide +kernel)
private theorem signRange86624 : Checked (pieceOK sweep) 86624 86656 :=
  checked_range _ 86624 32 (by decide +kernel)
private theorem signRange86656 : Checked (pieceOK sweep) 86656 86688 :=
  checked_range _ 86656 32 (by decide +kernel)
private theorem signRange86688 : Checked (pieceOK sweep) 86688 86720 :=
  checked_range _ 86688 32 (by decide +kernel)
private theorem signRange86720 : Checked (pieceOK sweep) 86720 86752 :=
  checked_range _ 86720 32 (by decide +kernel)
private theorem signRange86752 : Checked (pieceOK sweep) 86752 86784 :=
  checked_range _ 86752 32 (by decide +kernel)
private theorem signRange86784 : Checked (pieceOK sweep) 86784 86816 :=
  checked_range _ 86784 32 (by decide +kernel)
private theorem signRange86816 : Checked (pieceOK sweep) 86816 86848 :=
  checked_range _ 86816 32 (by decide +kernel)
private theorem signRange86848 : Checked (pieceOK sweep) 86848 86880 :=
  checked_range _ 86848 32 (by decide +kernel)
private theorem signRange86880 : Checked (pieceOK sweep) 86880 86912 :=
  checked_range _ 86880 32 (by decide +kernel)
private theorem signRange86912 : Checked (pieceOK sweep) 86912 86944 :=
  checked_range _ 86912 32 (by decide +kernel)
private theorem signRange86944 : Checked (pieceOK sweep) 86944 86976 :=
  checked_range _ 86944 32 (by decide +kernel)
private theorem signRange86976 : Checked (pieceOK sweep) 86976 87008 :=
  checked_range _ 86976 32 (by decide +kernel)
private theorem signRange87008 : Checked (pieceOK sweep) 87008 87040 :=
  checked_range _ 87008 32 (by decide +kernel)
theorem signBlock84 : Checked (pieceOK sweep) 86016 87040 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange86016 signRange86048) (Sweep.Checked.join signRange86080 signRange86112)) (Sweep.Checked.join (Sweep.Checked.join signRange86144 signRange86176) (Sweep.Checked.join signRange86208 signRange86240))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange86272 signRange86304) (Sweep.Checked.join signRange86336 signRange86368)) (Sweep.Checked.join (Sweep.Checked.join signRange86400 signRange86432) (Sweep.Checked.join signRange86464 signRange86496)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange86528 signRange86560) (Sweep.Checked.join signRange86592 signRange86624)) (Sweep.Checked.join (Sweep.Checked.join signRange86656 signRange86688) (Sweep.Checked.join signRange86720 signRange86752))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange86784 signRange86816) (Sweep.Checked.join signRange86848 signRange86880)) (Sweep.Checked.join (Sweep.Checked.join signRange86912 signRange86944) (Sweep.Checked.join signRange86976 signRange87008)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
