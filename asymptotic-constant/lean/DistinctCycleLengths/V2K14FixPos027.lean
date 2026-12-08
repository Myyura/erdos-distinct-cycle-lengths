module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange27648 : Checked (pieceOK sweep) 27648 27680 :=
  checked_range _ 27648 32 (by decide +kernel)
private theorem signRange27680 : Checked (pieceOK sweep) 27680 27712 :=
  checked_range _ 27680 32 (by decide +kernel)
private theorem signRange27712 : Checked (pieceOK sweep) 27712 27744 :=
  checked_range _ 27712 32 (by decide +kernel)
private theorem signRange27744 : Checked (pieceOK sweep) 27744 27776 :=
  checked_range _ 27744 32 (by decide +kernel)
private theorem signRange27776 : Checked (pieceOK sweep) 27776 27808 :=
  checked_range _ 27776 32 (by decide +kernel)
private theorem signRange27808 : Checked (pieceOK sweep) 27808 27840 :=
  checked_range _ 27808 32 (by decide +kernel)
private theorem signRange27840 : Checked (pieceOK sweep) 27840 27872 :=
  checked_range _ 27840 32 (by decide +kernel)
private theorem signRange27872 : Checked (pieceOK sweep) 27872 27904 :=
  checked_range _ 27872 32 (by decide +kernel)
private theorem signRange27904 : Checked (pieceOK sweep) 27904 27936 :=
  checked_range _ 27904 32 (by decide +kernel)
private theorem signRange27936 : Checked (pieceOK sweep) 27936 27968 :=
  checked_range _ 27936 32 (by decide +kernel)
private theorem signRange27968 : Checked (pieceOK sweep) 27968 28000 :=
  checked_range _ 27968 32 (by decide +kernel)
private theorem signRange28000 : Checked (pieceOK sweep) 28000 28032 :=
  checked_range _ 28000 32 (by decide +kernel)
private theorem signRange28032 : Checked (pieceOK sweep) 28032 28064 :=
  checked_range _ 28032 32 (by decide +kernel)
private theorem signRange28064 : Checked (pieceOK sweep) 28064 28096 :=
  checked_range _ 28064 32 (by decide +kernel)
private theorem signRange28096 : Checked (pieceOK sweep) 28096 28128 :=
  checked_range _ 28096 32 (by decide +kernel)
private theorem signRange28128 : Checked (pieceOK sweep) 28128 28160 :=
  checked_range _ 28128 32 (by decide +kernel)
private theorem signRange28160 : Checked (pieceOK sweep) 28160 28192 :=
  checked_range _ 28160 32 (by decide +kernel)
private theorem signRange28192 : Checked (pieceOK sweep) 28192 28224 :=
  checked_range _ 28192 32 (by decide +kernel)
private theorem signRange28224 : Checked (pieceOK sweep) 28224 28256 :=
  checked_range _ 28224 32 (by decide +kernel)
private theorem signRange28256 : Checked (pieceOK sweep) 28256 28288 :=
  checked_range _ 28256 32 (by decide +kernel)
private theorem signRange28288 : Checked (pieceOK sweep) 28288 28320 :=
  checked_range _ 28288 32 (by decide +kernel)
private theorem signRange28320 : Checked (pieceOK sweep) 28320 28352 :=
  checked_range _ 28320 32 (by decide +kernel)
private theorem signRange28352 : Checked (pieceOK sweep) 28352 28384 :=
  checked_range _ 28352 32 (by decide +kernel)
private theorem signRange28384 : Checked (pieceOK sweep) 28384 28416 :=
  checked_range _ 28384 32 (by decide +kernel)
private theorem signRange28416 : Checked (pieceOK sweep) 28416 28448 :=
  checked_range _ 28416 32 (by decide +kernel)
private theorem signRange28448 : Checked (pieceOK sweep) 28448 28480 :=
  checked_range _ 28448 32 (by decide +kernel)
private theorem signRange28480 : Checked (pieceOK sweep) 28480 28512 :=
  checked_range _ 28480 32 (by decide +kernel)
private theorem signRange28512 : Checked (pieceOK sweep) 28512 28544 :=
  checked_range _ 28512 32 (by decide +kernel)
private theorem signRange28544 : Checked (pieceOK sweep) 28544 28576 :=
  checked_range _ 28544 32 (by decide +kernel)
private theorem signRange28576 : Checked (pieceOK sweep) 28576 28608 :=
  checked_range _ 28576 32 (by decide +kernel)
private theorem signRange28608 : Checked (pieceOK sweep) 28608 28640 :=
  checked_range _ 28608 32 (by decide +kernel)
private theorem signRange28640 : Checked (pieceOK sweep) 28640 28672 :=
  checked_range _ 28640 32 (by decide +kernel)
theorem signBlock27 : Checked (pieceOK sweep) 27648 28672 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange27648 signRange27680) (Sweep.Checked.join signRange27712 signRange27744)) (Sweep.Checked.join (Sweep.Checked.join signRange27776 signRange27808) (Sweep.Checked.join signRange27840 signRange27872))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange27904 signRange27936) (Sweep.Checked.join signRange27968 signRange28000)) (Sweep.Checked.join (Sweep.Checked.join signRange28032 signRange28064) (Sweep.Checked.join signRange28096 signRange28128)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange28160 signRange28192) (Sweep.Checked.join signRange28224 signRange28256)) (Sweep.Checked.join (Sweep.Checked.join signRange28288 signRange28320) (Sweep.Checked.join signRange28352 signRange28384))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange28416 signRange28448) (Sweep.Checked.join signRange28480 signRange28512)) (Sweep.Checked.join (Sweep.Checked.join signRange28544 signRange28576) (Sweep.Checked.join signRange28608 signRange28640)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
