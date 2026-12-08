module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange47104 : Checked (pieceOK sweep) 47104 47136 :=
  checked_range _ 47104 32 (by decide +kernel)
private theorem signRange47136 : Checked (pieceOK sweep) 47136 47168 :=
  checked_range _ 47136 32 (by decide +kernel)
private theorem signRange47168 : Checked (pieceOK sweep) 47168 47200 :=
  checked_range _ 47168 32 (by decide +kernel)
private theorem signRange47200 : Checked (pieceOK sweep) 47200 47232 :=
  checked_range _ 47200 32 (by decide +kernel)
private theorem signRange47232 : Checked (pieceOK sweep) 47232 47264 :=
  checked_range _ 47232 32 (by decide +kernel)
private theorem signRange47264 : Checked (pieceOK sweep) 47264 47296 :=
  checked_range _ 47264 32 (by decide +kernel)
private theorem signRange47296 : Checked (pieceOK sweep) 47296 47328 :=
  checked_range _ 47296 32 (by decide +kernel)
private theorem signRange47328 : Checked (pieceOK sweep) 47328 47360 :=
  checked_range _ 47328 32 (by decide +kernel)
private theorem signRange47360 : Checked (pieceOK sweep) 47360 47392 :=
  checked_range _ 47360 32 (by decide +kernel)
private theorem signRange47392 : Checked (pieceOK sweep) 47392 47424 :=
  checked_range _ 47392 32 (by decide +kernel)
private theorem signRange47424 : Checked (pieceOK sweep) 47424 47456 :=
  checked_range _ 47424 32 (by decide +kernel)
private theorem signRange47456 : Checked (pieceOK sweep) 47456 47488 :=
  checked_range _ 47456 32 (by decide +kernel)
private theorem signRange47488 : Checked (pieceOK sweep) 47488 47520 :=
  checked_range _ 47488 32 (by decide +kernel)
private theorem signRange47520 : Checked (pieceOK sweep) 47520 47552 :=
  checked_range _ 47520 32 (by decide +kernel)
private theorem signRange47552 : Checked (pieceOK sweep) 47552 47584 :=
  checked_range _ 47552 32 (by decide +kernel)
private theorem signRange47584 : Checked (pieceOK sweep) 47584 47616 :=
  checked_range _ 47584 32 (by decide +kernel)
private theorem signRange47616 : Checked (pieceOK sweep) 47616 47648 :=
  checked_range _ 47616 32 (by decide +kernel)
private theorem signRange47648 : Checked (pieceOK sweep) 47648 47680 :=
  checked_range _ 47648 32 (by decide +kernel)
private theorem signRange47680 : Checked (pieceOK sweep) 47680 47712 :=
  checked_range _ 47680 32 (by decide +kernel)
private theorem signRange47712 : Checked (pieceOK sweep) 47712 47744 :=
  checked_range _ 47712 32 (by decide +kernel)
private theorem signRange47744 : Checked (pieceOK sweep) 47744 47776 :=
  checked_range _ 47744 32 (by decide +kernel)
private theorem signRange47776 : Checked (pieceOK sweep) 47776 47808 :=
  checked_range _ 47776 32 (by decide +kernel)
private theorem signRange47808 : Checked (pieceOK sweep) 47808 47840 :=
  checked_range _ 47808 32 (by decide +kernel)
private theorem signRange47840 : Checked (pieceOK sweep) 47840 47872 :=
  checked_range _ 47840 32 (by decide +kernel)
private theorem signRange47872 : Checked (pieceOK sweep) 47872 47904 :=
  checked_range _ 47872 32 (by decide +kernel)
private theorem signRange47904 : Checked (pieceOK sweep) 47904 47936 :=
  checked_range _ 47904 32 (by decide +kernel)
private theorem signRange47936 : Checked (pieceOK sweep) 47936 47968 :=
  checked_range _ 47936 32 (by decide +kernel)
private theorem signRange47968 : Checked (pieceOK sweep) 47968 48000 :=
  checked_range _ 47968 32 (by decide +kernel)
private theorem signRange48000 : Checked (pieceOK sweep) 48000 48032 :=
  checked_range _ 48000 32 (by decide +kernel)
private theorem signRange48032 : Checked (pieceOK sweep) 48032 48064 :=
  checked_range _ 48032 32 (by decide +kernel)
private theorem signRange48064 : Checked (pieceOK sweep) 48064 48096 :=
  checked_range _ 48064 32 (by decide +kernel)
private theorem signRange48096 : Checked (pieceOK sweep) 48096 48128 :=
  checked_range _ 48096 32 (by decide +kernel)
theorem signBlock46 : Checked (pieceOK sweep) 47104 48128 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange47104 signRange47136) (Sweep.Checked.join signRange47168 signRange47200)) (Sweep.Checked.join (Sweep.Checked.join signRange47232 signRange47264) (Sweep.Checked.join signRange47296 signRange47328))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange47360 signRange47392) (Sweep.Checked.join signRange47424 signRange47456)) (Sweep.Checked.join (Sweep.Checked.join signRange47488 signRange47520) (Sweep.Checked.join signRange47552 signRange47584)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange47616 signRange47648) (Sweep.Checked.join signRange47680 signRange47712)) (Sweep.Checked.join (Sweep.Checked.join signRange47744 signRange47776) (Sweep.Checked.join signRange47808 signRange47840))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange47872 signRange47904) (Sweep.Checked.join signRange47936 signRange47968)) (Sweep.Checked.join (Sweep.Checked.join signRange48000 signRange48032) (Sweep.Checked.join signRange48064 signRange48096)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
