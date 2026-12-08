module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange4096 : Checked (pieceOK sweep) 4096 4128 :=
  checked_range _ 4096 32 (by decide +kernel)
private theorem signRange4128 : Checked (pieceOK sweep) 4128 4160 :=
  checked_range _ 4128 32 (by decide +kernel)
private theorem signRange4160 : Checked (pieceOK sweep) 4160 4192 :=
  checked_range _ 4160 32 (by decide +kernel)
private theorem signRange4192 : Checked (pieceOK sweep) 4192 4224 :=
  checked_range _ 4192 32 (by decide +kernel)
private theorem signRange4224 : Checked (pieceOK sweep) 4224 4256 :=
  checked_range _ 4224 32 (by decide +kernel)
private theorem signRange4256 : Checked (pieceOK sweep) 4256 4288 :=
  checked_range _ 4256 32 (by decide +kernel)
private theorem signRange4288 : Checked (pieceOK sweep) 4288 4320 :=
  checked_range _ 4288 32 (by decide +kernel)
private theorem signRange4320 : Checked (pieceOK sweep) 4320 4352 :=
  checked_range _ 4320 32 (by decide +kernel)
private theorem signRange4352 : Checked (pieceOK sweep) 4352 4384 :=
  checked_range _ 4352 32 (by decide +kernel)
private theorem signRange4384 : Checked (pieceOK sweep) 4384 4416 :=
  checked_range _ 4384 32 (by decide +kernel)
private theorem signRange4416 : Checked (pieceOK sweep) 4416 4448 :=
  checked_range _ 4416 32 (by decide +kernel)
private theorem signRange4448 : Checked (pieceOK sweep) 4448 4480 :=
  checked_range _ 4448 32 (by decide +kernel)
private theorem signRange4480 : Checked (pieceOK sweep) 4480 4512 :=
  checked_range _ 4480 32 (by decide +kernel)
private theorem signRange4512 : Checked (pieceOK sweep) 4512 4544 :=
  checked_range _ 4512 32 (by decide +kernel)
private theorem signRange4544 : Checked (pieceOK sweep) 4544 4576 :=
  checked_range _ 4544 32 (by decide +kernel)
private theorem signRange4576 : Checked (pieceOK sweep) 4576 4608 :=
  checked_range _ 4576 32 (by decide +kernel)
private theorem signRange4608 : Checked (pieceOK sweep) 4608 4640 :=
  checked_range _ 4608 32 (by decide +kernel)
private theorem signRange4640 : Checked (pieceOK sweep) 4640 4672 :=
  checked_range _ 4640 32 (by decide +kernel)
private theorem signRange4672 : Checked (pieceOK sweep) 4672 4704 :=
  checked_range _ 4672 32 (by decide +kernel)
private theorem signRange4704 : Checked (pieceOK sweep) 4704 4736 :=
  checked_range _ 4704 32 (by decide +kernel)
private theorem signRange4736 : Checked (pieceOK sweep) 4736 4768 :=
  checked_range _ 4736 32 (by decide +kernel)
private theorem signRange4768 : Checked (pieceOK sweep) 4768 4800 :=
  checked_range _ 4768 32 (by decide +kernel)
private theorem signRange4800 : Checked (pieceOK sweep) 4800 4832 :=
  checked_range _ 4800 32 (by decide +kernel)
private theorem signRange4832 : Checked (pieceOK sweep) 4832 4864 :=
  checked_range _ 4832 32 (by decide +kernel)
private theorem signRange4864 : Checked (pieceOK sweep) 4864 4896 :=
  checked_range _ 4864 32 (by decide +kernel)
private theorem signRange4896 : Checked (pieceOK sweep) 4896 4928 :=
  checked_range _ 4896 32 (by decide +kernel)
private theorem signRange4928 : Checked (pieceOK sweep) 4928 4960 :=
  checked_range _ 4928 32 (by decide +kernel)
private theorem signRange4960 : Checked (pieceOK sweep) 4960 4992 :=
  checked_range _ 4960 32 (by decide +kernel)
private theorem signRange4992 : Checked (pieceOK sweep) 4992 5024 :=
  checked_range _ 4992 32 (by decide +kernel)
private theorem signRange5024 : Checked (pieceOK sweep) 5024 5056 :=
  checked_range _ 5024 32 (by decide +kernel)
private theorem signRange5056 : Checked (pieceOK sweep) 5056 5088 :=
  checked_range _ 5056 32 (by decide +kernel)
private theorem signRange5088 : Checked (pieceOK sweep) 5088 5120 :=
  checked_range _ 5088 32 (by decide +kernel)
theorem signBlock4 : Checked (pieceOK sweep) 4096 5120 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange4096 signRange4128) (Sweep.Checked.join signRange4160 signRange4192)) (Sweep.Checked.join (Sweep.Checked.join signRange4224 signRange4256) (Sweep.Checked.join signRange4288 signRange4320))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange4352 signRange4384) (Sweep.Checked.join signRange4416 signRange4448)) (Sweep.Checked.join (Sweep.Checked.join signRange4480 signRange4512) (Sweep.Checked.join signRange4544 signRange4576)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange4608 signRange4640) (Sweep.Checked.join signRange4672 signRange4704)) (Sweep.Checked.join (Sweep.Checked.join signRange4736 signRange4768) (Sweep.Checked.join signRange4800 signRange4832))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange4864 signRange4896) (Sweep.Checked.join signRange4928 signRange4960)) (Sweep.Checked.join (Sweep.Checked.join signRange4992 signRange5024) (Sweep.Checked.join signRange5056 signRange5088)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
