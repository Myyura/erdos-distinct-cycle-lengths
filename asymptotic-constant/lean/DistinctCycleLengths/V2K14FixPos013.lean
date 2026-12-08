module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange13312 : Checked (pieceOK sweep) 13312 13344 :=
  checked_range _ 13312 32 (by decide +kernel)
private theorem signRange13344 : Checked (pieceOK sweep) 13344 13376 :=
  checked_range _ 13344 32 (by decide +kernel)
private theorem signRange13376 : Checked (pieceOK sweep) 13376 13408 :=
  checked_range _ 13376 32 (by decide +kernel)
private theorem signRange13408 : Checked (pieceOK sweep) 13408 13440 :=
  checked_range _ 13408 32 (by decide +kernel)
private theorem signRange13440 : Checked (pieceOK sweep) 13440 13472 :=
  checked_range _ 13440 32 (by decide +kernel)
private theorem signRange13472 : Checked (pieceOK sweep) 13472 13504 :=
  checked_range _ 13472 32 (by decide +kernel)
private theorem signRange13504 : Checked (pieceOK sweep) 13504 13536 :=
  checked_range _ 13504 32 (by decide +kernel)
private theorem signRange13536 : Checked (pieceOK sweep) 13536 13568 :=
  checked_range _ 13536 32 (by decide +kernel)
private theorem signRange13568 : Checked (pieceOK sweep) 13568 13600 :=
  checked_range _ 13568 32 (by decide +kernel)
private theorem signRange13600 : Checked (pieceOK sweep) 13600 13632 :=
  checked_range _ 13600 32 (by decide +kernel)
private theorem signRange13632 : Checked (pieceOK sweep) 13632 13664 :=
  checked_range _ 13632 32 (by decide +kernel)
private theorem signRange13664 : Checked (pieceOK sweep) 13664 13696 :=
  checked_range _ 13664 32 (by decide +kernel)
private theorem signRange13696 : Checked (pieceOK sweep) 13696 13728 :=
  checked_range _ 13696 32 (by decide +kernel)
private theorem signRange13728 : Checked (pieceOK sweep) 13728 13760 :=
  checked_range _ 13728 32 (by decide +kernel)
private theorem signRange13760 : Checked (pieceOK sweep) 13760 13792 :=
  checked_range _ 13760 32 (by decide +kernel)
private theorem signRange13792 : Checked (pieceOK sweep) 13792 13824 :=
  checked_range _ 13792 32 (by decide +kernel)
private theorem signRange13824 : Checked (pieceOK sweep) 13824 13856 :=
  checked_range _ 13824 32 (by decide +kernel)
private theorem signRange13856 : Checked (pieceOK sweep) 13856 13888 :=
  checked_range _ 13856 32 (by decide +kernel)
private theorem signRange13888 : Checked (pieceOK sweep) 13888 13920 :=
  checked_range _ 13888 32 (by decide +kernel)
private theorem signRange13920 : Checked (pieceOK sweep) 13920 13952 :=
  checked_range _ 13920 32 (by decide +kernel)
private theorem signRange13952 : Checked (pieceOK sweep) 13952 13984 :=
  checked_range _ 13952 32 (by decide +kernel)
private theorem signRange13984 : Checked (pieceOK sweep) 13984 14016 :=
  checked_range _ 13984 32 (by decide +kernel)
private theorem signRange14016 : Checked (pieceOK sweep) 14016 14048 :=
  checked_range _ 14016 32 (by decide +kernel)
private theorem signRange14048 : Checked (pieceOK sweep) 14048 14080 :=
  checked_range _ 14048 32 (by decide +kernel)
private theorem signRange14080 : Checked (pieceOK sweep) 14080 14112 :=
  checked_range _ 14080 32 (by decide +kernel)
private theorem signRange14112 : Checked (pieceOK sweep) 14112 14144 :=
  checked_range _ 14112 32 (by decide +kernel)
private theorem signRange14144 : Checked (pieceOK sweep) 14144 14176 :=
  checked_range _ 14144 32 (by decide +kernel)
private theorem signRange14176 : Checked (pieceOK sweep) 14176 14208 :=
  checked_range _ 14176 32 (by decide +kernel)
private theorem signRange14208 : Checked (pieceOK sweep) 14208 14240 :=
  checked_range _ 14208 32 (by decide +kernel)
private theorem signRange14240 : Checked (pieceOK sweep) 14240 14272 :=
  checked_range _ 14240 32 (by decide +kernel)
private theorem signRange14272 : Checked (pieceOK sweep) 14272 14304 :=
  checked_range _ 14272 32 (by decide +kernel)
private theorem signRange14304 : Checked (pieceOK sweep) 14304 14336 :=
  checked_range _ 14304 32 (by decide +kernel)
theorem signBlock13 : Checked (pieceOK sweep) 13312 14336 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange13312 signRange13344) (Sweep.Checked.join signRange13376 signRange13408)) (Sweep.Checked.join (Sweep.Checked.join signRange13440 signRange13472) (Sweep.Checked.join signRange13504 signRange13536))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange13568 signRange13600) (Sweep.Checked.join signRange13632 signRange13664)) (Sweep.Checked.join (Sweep.Checked.join signRange13696 signRange13728) (Sweep.Checked.join signRange13760 signRange13792)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange13824 signRange13856) (Sweep.Checked.join signRange13888 signRange13920)) (Sweep.Checked.join (Sweep.Checked.join signRange13952 signRange13984) (Sweep.Checked.join signRange14016 signRange14048))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange14080 signRange14112) (Sweep.Checked.join signRange14144 signRange14176)) (Sweep.Checked.join (Sweep.Checked.join signRange14208 signRange14240) (Sweep.Checked.join signRange14272 signRange14304)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
