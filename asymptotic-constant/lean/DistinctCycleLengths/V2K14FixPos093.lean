module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange95232 : Checked (pieceOK sweep) 95232 95264 :=
  checked_range _ 95232 32 (by decide +kernel)
private theorem signRange95264 : Checked (pieceOK sweep) 95264 95296 :=
  checked_range _ 95264 32 (by decide +kernel)
private theorem signRange95296 : Checked (pieceOK sweep) 95296 95328 :=
  checked_range _ 95296 32 (by decide +kernel)
private theorem signRange95328 : Checked (pieceOK sweep) 95328 95360 :=
  checked_range _ 95328 32 (by decide +kernel)
private theorem signRange95360 : Checked (pieceOK sweep) 95360 95392 :=
  checked_range _ 95360 32 (by decide +kernel)
private theorem signRange95392 : Checked (pieceOK sweep) 95392 95424 :=
  checked_range _ 95392 32 (by decide +kernel)
private theorem signRange95424 : Checked (pieceOK sweep) 95424 95456 :=
  checked_range _ 95424 32 (by decide +kernel)
private theorem signRange95456 : Checked (pieceOK sweep) 95456 95488 :=
  checked_range _ 95456 32 (by decide +kernel)
private theorem signRange95488 : Checked (pieceOK sweep) 95488 95520 :=
  checked_range _ 95488 32 (by decide +kernel)
private theorem signRange95520 : Checked (pieceOK sweep) 95520 95552 :=
  checked_range _ 95520 32 (by decide +kernel)
private theorem signRange95552 : Checked (pieceOK sweep) 95552 95584 :=
  checked_range _ 95552 32 (by decide +kernel)
private theorem signRange95584 : Checked (pieceOK sweep) 95584 95616 :=
  checked_range _ 95584 32 (by decide +kernel)
private theorem signRange95616 : Checked (pieceOK sweep) 95616 95648 :=
  checked_range _ 95616 32 (by decide +kernel)
private theorem signRange95648 : Checked (pieceOK sweep) 95648 95680 :=
  checked_range _ 95648 32 (by decide +kernel)
private theorem signRange95680 : Checked (pieceOK sweep) 95680 95712 :=
  checked_range _ 95680 32 (by decide +kernel)
private theorem signRange95712 : Checked (pieceOK sweep) 95712 95744 :=
  checked_range _ 95712 32 (by decide +kernel)
private theorem signRange95744 : Checked (pieceOK sweep) 95744 95776 :=
  checked_range _ 95744 32 (by decide +kernel)
private theorem signRange95776 : Checked (pieceOK sweep) 95776 95808 :=
  checked_range _ 95776 32 (by decide +kernel)
private theorem signRange95808 : Checked (pieceOK sweep) 95808 95840 :=
  checked_range _ 95808 32 (by decide +kernel)
private theorem signRange95840 : Checked (pieceOK sweep) 95840 95872 :=
  checked_range _ 95840 32 (by decide +kernel)
private theorem signRange95872 : Checked (pieceOK sweep) 95872 95904 :=
  checked_range _ 95872 32 (by decide +kernel)
private theorem signRange95904 : Checked (pieceOK sweep) 95904 95936 :=
  checked_range _ 95904 32 (by decide +kernel)
private theorem signRange95936 : Checked (pieceOK sweep) 95936 95968 :=
  checked_range _ 95936 32 (by decide +kernel)
private theorem signRange95968 : Checked (pieceOK sweep) 95968 96000 :=
  checked_range _ 95968 32 (by decide +kernel)
private theorem signRange96000 : Checked (pieceOK sweep) 96000 96032 :=
  checked_range _ 96000 32 (by decide +kernel)
private theorem signRange96032 : Checked (pieceOK sweep) 96032 96064 :=
  checked_range _ 96032 32 (by decide +kernel)
private theorem signRange96064 : Checked (pieceOK sweep) 96064 96096 :=
  checked_range _ 96064 32 (by decide +kernel)
private theorem signRange96096 : Checked (pieceOK sweep) 96096 96128 :=
  checked_range _ 96096 32 (by decide +kernel)
private theorem signRange96128 : Checked (pieceOK sweep) 96128 96160 :=
  checked_range _ 96128 32 (by decide +kernel)
private theorem signRange96160 : Checked (pieceOK sweep) 96160 96192 :=
  checked_range _ 96160 32 (by decide +kernel)
private theorem signRange96192 : Checked (pieceOK sweep) 96192 96224 :=
  checked_range _ 96192 32 (by decide +kernel)
private theorem signRange96224 : Checked (pieceOK sweep) 96224 96256 :=
  checked_range _ 96224 32 (by decide +kernel)
theorem signBlock93 : Checked (pieceOK sweep) 95232 96256 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange95232 signRange95264) (Sweep.Checked.join signRange95296 signRange95328)) (Sweep.Checked.join (Sweep.Checked.join signRange95360 signRange95392) (Sweep.Checked.join signRange95424 signRange95456))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange95488 signRange95520) (Sweep.Checked.join signRange95552 signRange95584)) (Sweep.Checked.join (Sweep.Checked.join signRange95616 signRange95648) (Sweep.Checked.join signRange95680 signRange95712)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange95744 signRange95776) (Sweep.Checked.join signRange95808 signRange95840)) (Sweep.Checked.join (Sweep.Checked.join signRange95872 signRange95904) (Sweep.Checked.join signRange95936 signRange95968))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange96000 signRange96032) (Sweep.Checked.join signRange96064 signRange96096)) (Sweep.Checked.join (Sweep.Checked.join signRange96128 signRange96160) (Sweep.Checked.join signRange96192 signRange96224)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
