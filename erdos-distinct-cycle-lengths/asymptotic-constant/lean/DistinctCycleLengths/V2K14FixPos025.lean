module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange25600 : Checked (pieceOK sweep) 25600 25632 :=
  checked_range _ 25600 32 (by decide +kernel)
private theorem signRange25632 : Checked (pieceOK sweep) 25632 25664 :=
  checked_range _ 25632 32 (by decide +kernel)
private theorem signRange25664 : Checked (pieceOK sweep) 25664 25696 :=
  checked_range _ 25664 32 (by decide +kernel)
private theorem signRange25696 : Checked (pieceOK sweep) 25696 25728 :=
  checked_range _ 25696 32 (by decide +kernel)
private theorem signRange25728 : Checked (pieceOK sweep) 25728 25760 :=
  checked_range _ 25728 32 (by decide +kernel)
private theorem signRange25760 : Checked (pieceOK sweep) 25760 25792 :=
  checked_range _ 25760 32 (by decide +kernel)
private theorem signRange25792 : Checked (pieceOK sweep) 25792 25824 :=
  checked_range _ 25792 32 (by decide +kernel)
private theorem signRange25824 : Checked (pieceOK sweep) 25824 25856 :=
  checked_range _ 25824 32 (by decide +kernel)
private theorem signRange25856 : Checked (pieceOK sweep) 25856 25888 :=
  checked_range _ 25856 32 (by decide +kernel)
private theorem signRange25888 : Checked (pieceOK sweep) 25888 25920 :=
  checked_range _ 25888 32 (by decide +kernel)
private theorem signRange25920 : Checked (pieceOK sweep) 25920 25952 :=
  checked_range _ 25920 32 (by decide +kernel)
private theorem signRange25952 : Checked (pieceOK sweep) 25952 25984 :=
  checked_range _ 25952 32 (by decide +kernel)
private theorem signRange25984 : Checked (pieceOK sweep) 25984 26016 :=
  checked_range _ 25984 32 (by decide +kernel)
private theorem signRange26016 : Checked (pieceOK sweep) 26016 26048 :=
  checked_range _ 26016 32 (by decide +kernel)
private theorem signRange26048 : Checked (pieceOK sweep) 26048 26080 :=
  checked_range _ 26048 32 (by decide +kernel)
private theorem signRange26080 : Checked (pieceOK sweep) 26080 26112 :=
  checked_range _ 26080 32 (by decide +kernel)
private theorem signRange26112 : Checked (pieceOK sweep) 26112 26144 :=
  checked_range _ 26112 32 (by decide +kernel)
private theorem signRange26144 : Checked (pieceOK sweep) 26144 26176 :=
  checked_range _ 26144 32 (by decide +kernel)
private theorem signRange26176 : Checked (pieceOK sweep) 26176 26208 :=
  checked_range _ 26176 32 (by decide +kernel)
private theorem signRange26208 : Checked (pieceOK sweep) 26208 26240 :=
  checked_range _ 26208 32 (by decide +kernel)
private theorem signRange26240 : Checked (pieceOK sweep) 26240 26272 :=
  checked_range _ 26240 32 (by decide +kernel)
private theorem signRange26272 : Checked (pieceOK sweep) 26272 26304 :=
  checked_range _ 26272 32 (by decide +kernel)
private theorem signRange26304 : Checked (pieceOK sweep) 26304 26336 :=
  checked_range _ 26304 32 (by decide +kernel)
private theorem signRange26336 : Checked (pieceOK sweep) 26336 26368 :=
  checked_range _ 26336 32 (by decide +kernel)
private theorem signRange26368 : Checked (pieceOK sweep) 26368 26400 :=
  checked_range _ 26368 32 (by decide +kernel)
private theorem signRange26400 : Checked (pieceOK sweep) 26400 26432 :=
  checked_range _ 26400 32 (by decide +kernel)
private theorem signRange26432 : Checked (pieceOK sweep) 26432 26464 :=
  checked_range _ 26432 32 (by decide +kernel)
private theorem signRange26464 : Checked (pieceOK sweep) 26464 26496 :=
  checked_range _ 26464 32 (by decide +kernel)
private theorem signRange26496 : Checked (pieceOK sweep) 26496 26528 :=
  checked_range _ 26496 32 (by decide +kernel)
private theorem signRange26528 : Checked (pieceOK sweep) 26528 26560 :=
  checked_range _ 26528 32 (by decide +kernel)
private theorem signRange26560 : Checked (pieceOK sweep) 26560 26592 :=
  checked_range _ 26560 32 (by decide +kernel)
private theorem signRange26592 : Checked (pieceOK sweep) 26592 26624 :=
  checked_range _ 26592 32 (by decide +kernel)
theorem signBlock25 : Checked (pieceOK sweep) 25600 26624 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange25600 signRange25632) (Sweep.Checked.join signRange25664 signRange25696)) (Sweep.Checked.join (Sweep.Checked.join signRange25728 signRange25760) (Sweep.Checked.join signRange25792 signRange25824))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange25856 signRange25888) (Sweep.Checked.join signRange25920 signRange25952)) (Sweep.Checked.join (Sweep.Checked.join signRange25984 signRange26016) (Sweep.Checked.join signRange26048 signRange26080)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange26112 signRange26144) (Sweep.Checked.join signRange26176 signRange26208)) (Sweep.Checked.join (Sweep.Checked.join signRange26240 signRange26272) (Sweep.Checked.join signRange26304 signRange26336))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange26368 signRange26400) (Sweep.Checked.join signRange26432 signRange26464)) (Sweep.Checked.join (Sweep.Checked.join signRange26496 signRange26528) (Sweep.Checked.join signRange26560 signRange26592)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
