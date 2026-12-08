module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange65536 : Checked (pieceOK sweep) 65536 65568 :=
  checked_range _ 65536 32 (by decide +kernel)
private theorem signRange65568 : Checked (pieceOK sweep) 65568 65600 :=
  checked_range _ 65568 32 (by decide +kernel)
private theorem signRange65600 : Checked (pieceOK sweep) 65600 65632 :=
  checked_range _ 65600 32 (by decide +kernel)
private theorem signRange65632 : Checked (pieceOK sweep) 65632 65664 :=
  checked_range _ 65632 32 (by decide +kernel)
private theorem signRange65664 : Checked (pieceOK sweep) 65664 65696 :=
  checked_range _ 65664 32 (by decide +kernel)
private theorem signRange65696 : Checked (pieceOK sweep) 65696 65728 :=
  checked_range _ 65696 32 (by decide +kernel)
private theorem signRange65728 : Checked (pieceOK sweep) 65728 65760 :=
  checked_range _ 65728 32 (by decide +kernel)
private theorem signRange65760 : Checked (pieceOK sweep) 65760 65792 :=
  checked_range _ 65760 32 (by decide +kernel)
private theorem signRange65792 : Checked (pieceOK sweep) 65792 65824 :=
  checked_range _ 65792 32 (by decide +kernel)
private theorem signRange65824 : Checked (pieceOK sweep) 65824 65856 :=
  checked_range _ 65824 32 (by decide +kernel)
private theorem signRange65856 : Checked (pieceOK sweep) 65856 65888 :=
  checked_range _ 65856 32 (by decide +kernel)
private theorem signRange65888 : Checked (pieceOK sweep) 65888 65920 :=
  checked_range _ 65888 32 (by decide +kernel)
private theorem signRange65920 : Checked (pieceOK sweep) 65920 65952 :=
  checked_range _ 65920 32 (by decide +kernel)
private theorem signRange65952 : Checked (pieceOK sweep) 65952 65984 :=
  checked_range _ 65952 32 (by decide +kernel)
private theorem signRange65984 : Checked (pieceOK sweep) 65984 66016 :=
  checked_range _ 65984 32 (by decide +kernel)
private theorem signRange66016 : Checked (pieceOK sweep) 66016 66048 :=
  checked_range _ 66016 32 (by decide +kernel)
private theorem signRange66048 : Checked (pieceOK sweep) 66048 66080 :=
  checked_range _ 66048 32 (by decide +kernel)
private theorem signRange66080 : Checked (pieceOK sweep) 66080 66112 :=
  checked_range _ 66080 32 (by decide +kernel)
private theorem signRange66112 : Checked (pieceOK sweep) 66112 66144 :=
  checked_range _ 66112 32 (by decide +kernel)
private theorem signRange66144 : Checked (pieceOK sweep) 66144 66176 :=
  checked_range _ 66144 32 (by decide +kernel)
private theorem signRange66176 : Checked (pieceOK sweep) 66176 66208 :=
  checked_range _ 66176 32 (by decide +kernel)
private theorem signRange66208 : Checked (pieceOK sweep) 66208 66240 :=
  checked_range _ 66208 32 (by decide +kernel)
private theorem signRange66240 : Checked (pieceOK sweep) 66240 66272 :=
  checked_range _ 66240 32 (by decide +kernel)
private theorem signRange66272 : Checked (pieceOK sweep) 66272 66304 :=
  checked_range _ 66272 32 (by decide +kernel)
private theorem signRange66304 : Checked (pieceOK sweep) 66304 66336 :=
  checked_range _ 66304 32 (by decide +kernel)
private theorem signRange66336 : Checked (pieceOK sweep) 66336 66368 :=
  checked_range _ 66336 32 (by decide +kernel)
private theorem signRange66368 : Checked (pieceOK sweep) 66368 66400 :=
  checked_range _ 66368 32 (by decide +kernel)
private theorem signRange66400 : Checked (pieceOK sweep) 66400 66432 :=
  checked_range _ 66400 32 (by decide +kernel)
private theorem signRange66432 : Checked (pieceOK sweep) 66432 66464 :=
  checked_range _ 66432 32 (by decide +kernel)
private theorem signRange66464 : Checked (pieceOK sweep) 66464 66496 :=
  checked_range _ 66464 32 (by decide +kernel)
private theorem signRange66496 : Checked (pieceOK sweep) 66496 66528 :=
  checked_range _ 66496 32 (by decide +kernel)
private theorem signRange66528 : Checked (pieceOK sweep) 66528 66560 :=
  checked_range _ 66528 32 (by decide +kernel)
theorem signBlock64 : Checked (pieceOK sweep) 65536 66560 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange65536 signRange65568) (Sweep.Checked.join signRange65600 signRange65632)) (Sweep.Checked.join (Sweep.Checked.join signRange65664 signRange65696) (Sweep.Checked.join signRange65728 signRange65760))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange65792 signRange65824) (Sweep.Checked.join signRange65856 signRange65888)) (Sweep.Checked.join (Sweep.Checked.join signRange65920 signRange65952) (Sweep.Checked.join signRange65984 signRange66016)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange66048 signRange66080) (Sweep.Checked.join signRange66112 signRange66144)) (Sweep.Checked.join (Sweep.Checked.join signRange66176 signRange66208) (Sweep.Checked.join signRange66240 signRange66272))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange66304 signRange66336) (Sweep.Checked.join signRange66368 signRange66400)) (Sweep.Checked.join (Sweep.Checked.join signRange66432 signRange66464) (Sweep.Checked.join signRange66496 signRange66528)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
