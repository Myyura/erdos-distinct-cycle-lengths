module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange28672 : Checked (pieceOK sweep) 28672 28704 :=
  checked_range _ 28672 32 (by decide +kernel)
private theorem signRange28704 : Checked (pieceOK sweep) 28704 28736 :=
  checked_range _ 28704 32 (by decide +kernel)
private theorem signRange28736 : Checked (pieceOK sweep) 28736 28768 :=
  checked_range _ 28736 32 (by decide +kernel)
private theorem signRange28768 : Checked (pieceOK sweep) 28768 28800 :=
  checked_range _ 28768 32 (by decide +kernel)
private theorem signRange28800 : Checked (pieceOK sweep) 28800 28832 :=
  checked_range _ 28800 32 (by decide +kernel)
private theorem signRange28832 : Checked (pieceOK sweep) 28832 28864 :=
  checked_range _ 28832 32 (by decide +kernel)
private theorem signRange28864 : Checked (pieceOK sweep) 28864 28896 :=
  checked_range _ 28864 32 (by decide +kernel)
private theorem signRange28896 : Checked (pieceOK sweep) 28896 28928 :=
  checked_range _ 28896 32 (by decide +kernel)
private theorem signRange28928 : Checked (pieceOK sweep) 28928 28960 :=
  checked_range _ 28928 32 (by decide +kernel)
private theorem signRange28960 : Checked (pieceOK sweep) 28960 28992 :=
  checked_range _ 28960 32 (by decide +kernel)
private theorem signRange28992 : Checked (pieceOK sweep) 28992 29024 :=
  checked_range _ 28992 32 (by decide +kernel)
private theorem signRange29024 : Checked (pieceOK sweep) 29024 29056 :=
  checked_range _ 29024 32 (by decide +kernel)
private theorem signRange29056 : Checked (pieceOK sweep) 29056 29088 :=
  checked_range _ 29056 32 (by decide +kernel)
private theorem signRange29088 : Checked (pieceOK sweep) 29088 29120 :=
  checked_range _ 29088 32 (by decide +kernel)
private theorem signRange29120 : Checked (pieceOK sweep) 29120 29152 :=
  checked_range _ 29120 32 (by decide +kernel)
private theorem signRange29152 : Checked (pieceOK sweep) 29152 29184 :=
  checked_range _ 29152 32 (by decide +kernel)
private theorem signRange29184 : Checked (pieceOK sweep) 29184 29216 :=
  checked_range _ 29184 32 (by decide +kernel)
private theorem signRange29216 : Checked (pieceOK sweep) 29216 29248 :=
  checked_range _ 29216 32 (by decide +kernel)
private theorem signRange29248 : Checked (pieceOK sweep) 29248 29280 :=
  checked_range _ 29248 32 (by decide +kernel)
private theorem signRange29280 : Checked (pieceOK sweep) 29280 29312 :=
  checked_range _ 29280 32 (by decide +kernel)
private theorem signRange29312 : Checked (pieceOK sweep) 29312 29344 :=
  checked_range _ 29312 32 (by decide +kernel)
private theorem signRange29344 : Checked (pieceOK sweep) 29344 29376 :=
  checked_range _ 29344 32 (by decide +kernel)
private theorem signRange29376 : Checked (pieceOK sweep) 29376 29408 :=
  checked_range _ 29376 32 (by decide +kernel)
private theorem signRange29408 : Checked (pieceOK sweep) 29408 29440 :=
  checked_range _ 29408 32 (by decide +kernel)
private theorem signRange29440 : Checked (pieceOK sweep) 29440 29472 :=
  checked_range _ 29440 32 (by decide +kernel)
private theorem signRange29472 : Checked (pieceOK sweep) 29472 29504 :=
  checked_range _ 29472 32 (by decide +kernel)
private theorem signRange29504 : Checked (pieceOK sweep) 29504 29536 :=
  checked_range _ 29504 32 (by decide +kernel)
private theorem signRange29536 : Checked (pieceOK sweep) 29536 29568 :=
  checked_range _ 29536 32 (by decide +kernel)
private theorem signRange29568 : Checked (pieceOK sweep) 29568 29600 :=
  checked_range _ 29568 32 (by decide +kernel)
private theorem signRange29600 : Checked (pieceOK sweep) 29600 29632 :=
  checked_range _ 29600 32 (by decide +kernel)
private theorem signRange29632 : Checked (pieceOK sweep) 29632 29664 :=
  checked_range _ 29632 32 (by decide +kernel)
private theorem signRange29664 : Checked (pieceOK sweep) 29664 29696 :=
  checked_range _ 29664 32 (by decide +kernel)
theorem signBlock28 : Checked (pieceOK sweep) 28672 29696 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange28672 signRange28704) (Sweep.Checked.join signRange28736 signRange28768)) (Sweep.Checked.join (Sweep.Checked.join signRange28800 signRange28832) (Sweep.Checked.join signRange28864 signRange28896))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange28928 signRange28960) (Sweep.Checked.join signRange28992 signRange29024)) (Sweep.Checked.join (Sweep.Checked.join signRange29056 signRange29088) (Sweep.Checked.join signRange29120 signRange29152)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange29184 signRange29216) (Sweep.Checked.join signRange29248 signRange29280)) (Sweep.Checked.join (Sweep.Checked.join signRange29312 signRange29344) (Sweep.Checked.join signRange29376 signRange29408))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange29440 signRange29472) (Sweep.Checked.join signRange29504 signRange29536)) (Sweep.Checked.join (Sweep.Checked.join signRange29568 signRange29600) (Sweep.Checked.join signRange29632 signRange29664)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
