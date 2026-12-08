module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange5120 : Checked (pieceOK sweep) 5120 5152 :=
  checked_range _ 5120 32 (by decide +kernel)
private theorem signRange5152 : Checked (pieceOK sweep) 5152 5184 :=
  checked_range _ 5152 32 (by decide +kernel)
private theorem signRange5184 : Checked (pieceOK sweep) 5184 5216 :=
  checked_range _ 5184 32 (by decide +kernel)
private theorem signRange5216 : Checked (pieceOK sweep) 5216 5248 :=
  checked_range _ 5216 32 (by decide +kernel)
private theorem signRange5248 : Checked (pieceOK sweep) 5248 5280 :=
  checked_range _ 5248 32 (by decide +kernel)
private theorem signRange5280 : Checked (pieceOK sweep) 5280 5312 :=
  checked_range _ 5280 32 (by decide +kernel)
private theorem signRange5312 : Checked (pieceOK sweep) 5312 5344 :=
  checked_range _ 5312 32 (by decide +kernel)
private theorem signRange5344 : Checked (pieceOK sweep) 5344 5376 :=
  checked_range _ 5344 32 (by decide +kernel)
private theorem signRange5376 : Checked (pieceOK sweep) 5376 5408 :=
  checked_range _ 5376 32 (by decide +kernel)
private theorem signRange5408 : Checked (pieceOK sweep) 5408 5440 :=
  checked_range _ 5408 32 (by decide +kernel)
private theorem signRange5440 : Checked (pieceOK sweep) 5440 5472 :=
  checked_range _ 5440 32 (by decide +kernel)
private theorem signRange5472 : Checked (pieceOK sweep) 5472 5504 :=
  checked_range _ 5472 32 (by decide +kernel)
private theorem signRange5504 : Checked (pieceOK sweep) 5504 5536 :=
  checked_range _ 5504 32 (by decide +kernel)
private theorem signRange5536 : Checked (pieceOK sweep) 5536 5568 :=
  checked_range _ 5536 32 (by decide +kernel)
private theorem signRange5568 : Checked (pieceOK sweep) 5568 5600 :=
  checked_range _ 5568 32 (by decide +kernel)
private theorem signRange5600 : Checked (pieceOK sweep) 5600 5632 :=
  checked_range _ 5600 32 (by decide +kernel)
private theorem signRange5632 : Checked (pieceOK sweep) 5632 5664 :=
  checked_range _ 5632 32 (by decide +kernel)
private theorem signRange5664 : Checked (pieceOK sweep) 5664 5696 :=
  checked_range _ 5664 32 (by decide +kernel)
private theorem signRange5696 : Checked (pieceOK sweep) 5696 5728 :=
  checked_range _ 5696 32 (by decide +kernel)
private theorem signRange5728 : Checked (pieceOK sweep) 5728 5760 :=
  checked_range _ 5728 32 (by decide +kernel)
private theorem signRange5760 : Checked (pieceOK sweep) 5760 5792 :=
  checked_range _ 5760 32 (by decide +kernel)
private theorem signRange5792 : Checked (pieceOK sweep) 5792 5824 :=
  checked_range _ 5792 32 (by decide +kernel)
private theorem signRange5824 : Checked (pieceOK sweep) 5824 5856 :=
  checked_range _ 5824 32 (by decide +kernel)
private theorem signRange5856 : Checked (pieceOK sweep) 5856 5888 :=
  checked_range _ 5856 32 (by decide +kernel)
private theorem signRange5888 : Checked (pieceOK sweep) 5888 5920 :=
  checked_range _ 5888 32 (by decide +kernel)
private theorem signRange5920 : Checked (pieceOK sweep) 5920 5952 :=
  checked_range _ 5920 32 (by decide +kernel)
private theorem signRange5952 : Checked (pieceOK sweep) 5952 5984 :=
  checked_range _ 5952 32 (by decide +kernel)
private theorem signRange5984 : Checked (pieceOK sweep) 5984 6016 :=
  checked_range _ 5984 32 (by decide +kernel)
private theorem signRange6016 : Checked (pieceOK sweep) 6016 6048 :=
  checked_range _ 6016 32 (by decide +kernel)
private theorem signRange6048 : Checked (pieceOK sweep) 6048 6080 :=
  checked_range _ 6048 32 (by decide +kernel)
private theorem signRange6080 : Checked (pieceOK sweep) 6080 6112 :=
  checked_range _ 6080 32 (by decide +kernel)
private theorem signRange6112 : Checked (pieceOK sweep) 6112 6144 :=
  checked_range _ 6112 32 (by decide +kernel)
theorem signBlock5 : Checked (pieceOK sweep) 5120 6144 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange5120 signRange5152) (Sweep.Checked.join signRange5184 signRange5216)) (Sweep.Checked.join (Sweep.Checked.join signRange5248 signRange5280) (Sweep.Checked.join signRange5312 signRange5344))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange5376 signRange5408) (Sweep.Checked.join signRange5440 signRange5472)) (Sweep.Checked.join (Sweep.Checked.join signRange5504 signRange5536) (Sweep.Checked.join signRange5568 signRange5600)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange5632 signRange5664) (Sweep.Checked.join signRange5696 signRange5728)) (Sweep.Checked.join (Sweep.Checked.join signRange5760 signRange5792) (Sweep.Checked.join signRange5824 signRange5856))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange5888 signRange5920) (Sweep.Checked.join signRange5952 signRange5984)) (Sweep.Checked.join (Sweep.Checked.join signRange6016 signRange6048) (Sweep.Checked.join signRange6080 signRange6112)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
