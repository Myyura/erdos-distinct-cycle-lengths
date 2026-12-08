module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange37888 : Checked (pieceOK sweep) 37888 37920 :=
  checked_range _ 37888 32 (by decide +kernel)
private theorem signRange37920 : Checked (pieceOK sweep) 37920 37952 :=
  checked_range _ 37920 32 (by decide +kernel)
private theorem signRange37952 : Checked (pieceOK sweep) 37952 37984 :=
  checked_range _ 37952 32 (by decide +kernel)
private theorem signRange37984 : Checked (pieceOK sweep) 37984 38016 :=
  checked_range _ 37984 32 (by decide +kernel)
private theorem signRange38016 : Checked (pieceOK sweep) 38016 38048 :=
  checked_range _ 38016 32 (by decide +kernel)
private theorem signRange38048 : Checked (pieceOK sweep) 38048 38080 :=
  checked_range _ 38048 32 (by decide +kernel)
private theorem signRange38080 : Checked (pieceOK sweep) 38080 38112 :=
  checked_range _ 38080 32 (by decide +kernel)
private theorem signRange38112 : Checked (pieceOK sweep) 38112 38144 :=
  checked_range _ 38112 32 (by decide +kernel)
private theorem signRange38144 : Checked (pieceOK sweep) 38144 38176 :=
  checked_range _ 38144 32 (by decide +kernel)
private theorem signRange38176 : Checked (pieceOK sweep) 38176 38208 :=
  checked_range _ 38176 32 (by decide +kernel)
private theorem signRange38208 : Checked (pieceOK sweep) 38208 38240 :=
  checked_range _ 38208 32 (by decide +kernel)
private theorem signRange38240 : Checked (pieceOK sweep) 38240 38272 :=
  checked_range _ 38240 32 (by decide +kernel)
private theorem signRange38272 : Checked (pieceOK sweep) 38272 38304 :=
  checked_range _ 38272 32 (by decide +kernel)
private theorem signRange38304 : Checked (pieceOK sweep) 38304 38336 :=
  checked_range _ 38304 32 (by decide +kernel)
private theorem signRange38336 : Checked (pieceOK sweep) 38336 38368 :=
  checked_range _ 38336 32 (by decide +kernel)
private theorem signRange38368 : Checked (pieceOK sweep) 38368 38400 :=
  checked_range _ 38368 32 (by decide +kernel)
private theorem signRange38400 : Checked (pieceOK sweep) 38400 38432 :=
  checked_range _ 38400 32 (by decide +kernel)
private theorem signRange38432 : Checked (pieceOK sweep) 38432 38464 :=
  checked_range _ 38432 32 (by decide +kernel)
private theorem signRange38464 : Checked (pieceOK sweep) 38464 38496 :=
  checked_range _ 38464 32 (by decide +kernel)
private theorem signRange38496 : Checked (pieceOK sweep) 38496 38528 :=
  checked_range _ 38496 32 (by decide +kernel)
private theorem signRange38528 : Checked (pieceOK sweep) 38528 38560 :=
  checked_range _ 38528 32 (by decide +kernel)
private theorem signRange38560 : Checked (pieceOK sweep) 38560 38592 :=
  checked_range _ 38560 32 (by decide +kernel)
private theorem signRange38592 : Checked (pieceOK sweep) 38592 38624 :=
  checked_range _ 38592 32 (by decide +kernel)
private theorem signRange38624 : Checked (pieceOK sweep) 38624 38656 :=
  checked_range _ 38624 32 (by decide +kernel)
private theorem signRange38656 : Checked (pieceOK sweep) 38656 38688 :=
  checked_range _ 38656 32 (by decide +kernel)
private theorem signRange38688 : Checked (pieceOK sweep) 38688 38720 :=
  checked_range _ 38688 32 (by decide +kernel)
private theorem signRange38720 : Checked (pieceOK sweep) 38720 38752 :=
  checked_range _ 38720 32 (by decide +kernel)
private theorem signRange38752 : Checked (pieceOK sweep) 38752 38784 :=
  checked_range _ 38752 32 (by decide +kernel)
private theorem signRange38784 : Checked (pieceOK sweep) 38784 38816 :=
  checked_range _ 38784 32 (by decide +kernel)
private theorem signRange38816 : Checked (pieceOK sweep) 38816 38848 :=
  checked_range _ 38816 32 (by decide +kernel)
private theorem signRange38848 : Checked (pieceOK sweep) 38848 38880 :=
  checked_range _ 38848 32 (by decide +kernel)
private theorem signRange38880 : Checked (pieceOK sweep) 38880 38912 :=
  checked_range _ 38880 32 (by decide +kernel)
theorem signBlock37 : Checked (pieceOK sweep) 37888 38912 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange37888 signRange37920) (Sweep.Checked.join signRange37952 signRange37984)) (Sweep.Checked.join (Sweep.Checked.join signRange38016 signRange38048) (Sweep.Checked.join signRange38080 signRange38112))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange38144 signRange38176) (Sweep.Checked.join signRange38208 signRange38240)) (Sweep.Checked.join (Sweep.Checked.join signRange38272 signRange38304) (Sweep.Checked.join signRange38336 signRange38368)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange38400 signRange38432) (Sweep.Checked.join signRange38464 signRange38496)) (Sweep.Checked.join (Sweep.Checked.join signRange38528 signRange38560) (Sweep.Checked.join signRange38592 signRange38624))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange38656 signRange38688) (Sweep.Checked.join signRange38720 signRange38752)) (Sweep.Checked.join (Sweep.Checked.join signRange38784 signRange38816) (Sweep.Checked.join signRange38848 signRange38880)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
