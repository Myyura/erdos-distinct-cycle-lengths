module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange54272 : Checked (pieceOK sweep) 54272 54304 :=
  checked_range _ 54272 32 (by decide +kernel)
private theorem signRange54304 : Checked (pieceOK sweep) 54304 54336 :=
  checked_range _ 54304 32 (by decide +kernel)
private theorem signRange54336 : Checked (pieceOK sweep) 54336 54368 :=
  checked_range _ 54336 32 (by decide +kernel)
private theorem signRange54368 : Checked (pieceOK sweep) 54368 54400 :=
  checked_range _ 54368 32 (by decide +kernel)
private theorem signRange54400 : Checked (pieceOK sweep) 54400 54432 :=
  checked_range _ 54400 32 (by decide +kernel)
private theorem signRange54432 : Checked (pieceOK sweep) 54432 54464 :=
  checked_range _ 54432 32 (by decide +kernel)
private theorem signRange54464 : Checked (pieceOK sweep) 54464 54496 :=
  checked_range _ 54464 32 (by decide +kernel)
private theorem signRange54496 : Checked (pieceOK sweep) 54496 54528 :=
  checked_range _ 54496 32 (by decide +kernel)
private theorem signRange54528 : Checked (pieceOK sweep) 54528 54560 :=
  checked_range _ 54528 32 (by decide +kernel)
private theorem signRange54560 : Checked (pieceOK sweep) 54560 54592 :=
  checked_range _ 54560 32 (by decide +kernel)
private theorem signRange54592 : Checked (pieceOK sweep) 54592 54624 :=
  checked_range _ 54592 32 (by decide +kernel)
private theorem signRange54624 : Checked (pieceOK sweep) 54624 54656 :=
  checked_range _ 54624 32 (by decide +kernel)
private theorem signRange54656 : Checked (pieceOK sweep) 54656 54688 :=
  checked_range _ 54656 32 (by decide +kernel)
private theorem signRange54688 : Checked (pieceOK sweep) 54688 54720 :=
  checked_range _ 54688 32 (by decide +kernel)
private theorem signRange54720 : Checked (pieceOK sweep) 54720 54752 :=
  checked_range _ 54720 32 (by decide +kernel)
private theorem signRange54752 : Checked (pieceOK sweep) 54752 54784 :=
  checked_range _ 54752 32 (by decide +kernel)
private theorem signRange54784 : Checked (pieceOK sweep) 54784 54816 :=
  checked_range _ 54784 32 (by decide +kernel)
private theorem signRange54816 : Checked (pieceOK sweep) 54816 54848 :=
  checked_range _ 54816 32 (by decide +kernel)
private theorem signRange54848 : Checked (pieceOK sweep) 54848 54880 :=
  checked_range _ 54848 32 (by decide +kernel)
private theorem signRange54880 : Checked (pieceOK sweep) 54880 54912 :=
  checked_range _ 54880 32 (by decide +kernel)
private theorem signRange54912 : Checked (pieceOK sweep) 54912 54944 :=
  checked_range _ 54912 32 (by decide +kernel)
private theorem signRange54944 : Checked (pieceOK sweep) 54944 54976 :=
  checked_range _ 54944 32 (by decide +kernel)
private theorem signRange54976 : Checked (pieceOK sweep) 54976 55008 :=
  checked_range _ 54976 32 (by decide +kernel)
private theorem signRange55008 : Checked (pieceOK sweep) 55008 55040 :=
  checked_range _ 55008 32 (by decide +kernel)
private theorem signRange55040 : Checked (pieceOK sweep) 55040 55072 :=
  checked_range _ 55040 32 (by decide +kernel)
private theorem signRange55072 : Checked (pieceOK sweep) 55072 55104 :=
  checked_range _ 55072 32 (by decide +kernel)
private theorem signRange55104 : Checked (pieceOK sweep) 55104 55136 :=
  checked_range _ 55104 32 (by decide +kernel)
private theorem signRange55136 : Checked (pieceOK sweep) 55136 55168 :=
  checked_range _ 55136 32 (by decide +kernel)
private theorem signRange55168 : Checked (pieceOK sweep) 55168 55200 :=
  checked_range _ 55168 32 (by decide +kernel)
private theorem signRange55200 : Checked (pieceOK sweep) 55200 55232 :=
  checked_range _ 55200 32 (by decide +kernel)
private theorem signRange55232 : Checked (pieceOK sweep) 55232 55264 :=
  checked_range _ 55232 32 (by decide +kernel)
private theorem signRange55264 : Checked (pieceOK sweep) 55264 55296 :=
  checked_range _ 55264 32 (by decide +kernel)
theorem signBlock53 : Checked (pieceOK sweep) 54272 55296 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange54272 signRange54304) (Sweep.Checked.join signRange54336 signRange54368)) (Sweep.Checked.join (Sweep.Checked.join signRange54400 signRange54432) (Sweep.Checked.join signRange54464 signRange54496))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange54528 signRange54560) (Sweep.Checked.join signRange54592 signRange54624)) (Sweep.Checked.join (Sweep.Checked.join signRange54656 signRange54688) (Sweep.Checked.join signRange54720 signRange54752)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange54784 signRange54816) (Sweep.Checked.join signRange54848 signRange54880)) (Sweep.Checked.join (Sweep.Checked.join signRange54912 signRange54944) (Sweep.Checked.join signRange54976 signRange55008))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange55040 signRange55072) (Sweep.Checked.join signRange55104 signRange55136)) (Sweep.Checked.join (Sweep.Checked.join signRange55168 signRange55200) (Sweep.Checked.join signRange55232 signRange55264)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
