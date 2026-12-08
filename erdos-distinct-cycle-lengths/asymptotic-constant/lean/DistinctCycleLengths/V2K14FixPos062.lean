module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange63488 : Checked (pieceOK sweep) 63488 63520 :=
  checked_range _ 63488 32 (by decide +kernel)
private theorem signRange63520 : Checked (pieceOK sweep) 63520 63552 :=
  checked_range _ 63520 32 (by decide +kernel)
private theorem signRange63552 : Checked (pieceOK sweep) 63552 63584 :=
  checked_range _ 63552 32 (by decide +kernel)
private theorem signRange63584 : Checked (pieceOK sweep) 63584 63616 :=
  checked_range _ 63584 32 (by decide +kernel)
private theorem signRange63616 : Checked (pieceOK sweep) 63616 63648 :=
  checked_range _ 63616 32 (by decide +kernel)
private theorem signRange63648 : Checked (pieceOK sweep) 63648 63680 :=
  checked_range _ 63648 32 (by decide +kernel)
private theorem signRange63680 : Checked (pieceOK sweep) 63680 63712 :=
  checked_range _ 63680 32 (by decide +kernel)
private theorem signRange63712 : Checked (pieceOK sweep) 63712 63744 :=
  checked_range _ 63712 32 (by decide +kernel)
private theorem signRange63744 : Checked (pieceOK sweep) 63744 63776 :=
  checked_range _ 63744 32 (by decide +kernel)
private theorem signRange63776 : Checked (pieceOK sweep) 63776 63808 :=
  checked_range _ 63776 32 (by decide +kernel)
private theorem signRange63808 : Checked (pieceOK sweep) 63808 63840 :=
  checked_range _ 63808 32 (by decide +kernel)
private theorem signRange63840 : Checked (pieceOK sweep) 63840 63872 :=
  checked_range _ 63840 32 (by decide +kernel)
private theorem signRange63872 : Checked (pieceOK sweep) 63872 63904 :=
  checked_range _ 63872 32 (by decide +kernel)
private theorem signRange63904 : Checked (pieceOK sweep) 63904 63936 :=
  checked_range _ 63904 32 (by decide +kernel)
private theorem signRange63936 : Checked (pieceOK sweep) 63936 63968 :=
  checked_range _ 63936 32 (by decide +kernel)
private theorem signRange63968 : Checked (pieceOK sweep) 63968 64000 :=
  checked_range _ 63968 32 (by decide +kernel)
private theorem signRange64000 : Checked (pieceOK sweep) 64000 64032 :=
  checked_range _ 64000 32 (by decide +kernel)
private theorem signRange64032 : Checked (pieceOK sweep) 64032 64064 :=
  checked_range _ 64032 32 (by decide +kernel)
private theorem signRange64064 : Checked (pieceOK sweep) 64064 64096 :=
  checked_range _ 64064 32 (by decide +kernel)
private theorem signRange64096 : Checked (pieceOK sweep) 64096 64128 :=
  checked_range _ 64096 32 (by decide +kernel)
private theorem signRange64128 : Checked (pieceOK sweep) 64128 64160 :=
  checked_range _ 64128 32 (by decide +kernel)
private theorem signRange64160 : Checked (pieceOK sweep) 64160 64192 :=
  checked_range _ 64160 32 (by decide +kernel)
private theorem signRange64192 : Checked (pieceOK sweep) 64192 64224 :=
  checked_range _ 64192 32 (by decide +kernel)
private theorem signRange64224 : Checked (pieceOK sweep) 64224 64256 :=
  checked_range _ 64224 32 (by decide +kernel)
private theorem signRange64256 : Checked (pieceOK sweep) 64256 64288 :=
  checked_range _ 64256 32 (by decide +kernel)
private theorem signRange64288 : Checked (pieceOK sweep) 64288 64320 :=
  checked_range _ 64288 32 (by decide +kernel)
private theorem signRange64320 : Checked (pieceOK sweep) 64320 64352 :=
  checked_range _ 64320 32 (by decide +kernel)
private theorem signRange64352 : Checked (pieceOK sweep) 64352 64384 :=
  checked_range _ 64352 32 (by decide +kernel)
private theorem signRange64384 : Checked (pieceOK sweep) 64384 64416 :=
  checked_range _ 64384 32 (by decide +kernel)
private theorem signRange64416 : Checked (pieceOK sweep) 64416 64448 :=
  checked_range _ 64416 32 (by decide +kernel)
private theorem signRange64448 : Checked (pieceOK sweep) 64448 64480 :=
  checked_range _ 64448 32 (by decide +kernel)
private theorem signRange64480 : Checked (pieceOK sweep) 64480 64512 :=
  checked_range _ 64480 32 (by decide +kernel)
theorem signBlock62 : Checked (pieceOK sweep) 63488 64512 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange63488 signRange63520) (Sweep.Checked.join signRange63552 signRange63584)) (Sweep.Checked.join (Sweep.Checked.join signRange63616 signRange63648) (Sweep.Checked.join signRange63680 signRange63712))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange63744 signRange63776) (Sweep.Checked.join signRange63808 signRange63840)) (Sweep.Checked.join (Sweep.Checked.join signRange63872 signRange63904) (Sweep.Checked.join signRange63936 signRange63968)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange64000 signRange64032) (Sweep.Checked.join signRange64064 signRange64096)) (Sweep.Checked.join (Sweep.Checked.join signRange64128 signRange64160) (Sweep.Checked.join signRange64192 signRange64224))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange64256 signRange64288) (Sweep.Checked.join signRange64320 signRange64352)) (Sweep.Checked.join (Sweep.Checked.join signRange64384 signRange64416) (Sweep.Checked.join signRange64448 signRange64480)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
