module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange66560 : Checked (pieceOK sweep) 66560 66592 :=
  checked_range _ 66560 32 (by decide +kernel)
private theorem signRange66592 : Checked (pieceOK sweep) 66592 66624 :=
  checked_range _ 66592 32 (by decide +kernel)
private theorem signRange66624 : Checked (pieceOK sweep) 66624 66656 :=
  checked_range _ 66624 32 (by decide +kernel)
private theorem signRange66656 : Checked (pieceOK sweep) 66656 66688 :=
  checked_range _ 66656 32 (by decide +kernel)
private theorem signRange66688 : Checked (pieceOK sweep) 66688 66720 :=
  checked_range _ 66688 32 (by decide +kernel)
private theorem signRange66720 : Checked (pieceOK sweep) 66720 66752 :=
  checked_range _ 66720 32 (by decide +kernel)
private theorem signRange66752 : Checked (pieceOK sweep) 66752 66784 :=
  checked_range _ 66752 32 (by decide +kernel)
private theorem signRange66784 : Checked (pieceOK sweep) 66784 66816 :=
  checked_range _ 66784 32 (by decide +kernel)
private theorem signRange66816 : Checked (pieceOK sweep) 66816 66848 :=
  checked_range _ 66816 32 (by decide +kernel)
private theorem signRange66848 : Checked (pieceOK sweep) 66848 66880 :=
  checked_range _ 66848 32 (by decide +kernel)
private theorem signRange66880 : Checked (pieceOK sweep) 66880 66912 :=
  checked_range _ 66880 32 (by decide +kernel)
private theorem signRange66912 : Checked (pieceOK sweep) 66912 66944 :=
  checked_range _ 66912 32 (by decide +kernel)
private theorem signRange66944 : Checked (pieceOK sweep) 66944 66976 :=
  checked_range _ 66944 32 (by decide +kernel)
private theorem signRange66976 : Checked (pieceOK sweep) 66976 67008 :=
  checked_range _ 66976 32 (by decide +kernel)
private theorem signRange67008 : Checked (pieceOK sweep) 67008 67040 :=
  checked_range _ 67008 32 (by decide +kernel)
private theorem signRange67040 : Checked (pieceOK sweep) 67040 67072 :=
  checked_range _ 67040 32 (by decide +kernel)
private theorem signRange67072 : Checked (pieceOK sweep) 67072 67104 :=
  checked_range _ 67072 32 (by decide +kernel)
private theorem signRange67104 : Checked (pieceOK sweep) 67104 67136 :=
  checked_range _ 67104 32 (by decide +kernel)
private theorem signRange67136 : Checked (pieceOK sweep) 67136 67168 :=
  checked_range _ 67136 32 (by decide +kernel)
private theorem signRange67168 : Checked (pieceOK sweep) 67168 67200 :=
  checked_range _ 67168 32 (by decide +kernel)
private theorem signRange67200 : Checked (pieceOK sweep) 67200 67232 :=
  checked_range _ 67200 32 (by decide +kernel)
private theorem signRange67232 : Checked (pieceOK sweep) 67232 67264 :=
  checked_range _ 67232 32 (by decide +kernel)
private theorem signRange67264 : Checked (pieceOK sweep) 67264 67296 :=
  checked_range _ 67264 32 (by decide +kernel)
private theorem signRange67296 : Checked (pieceOK sweep) 67296 67328 :=
  checked_range _ 67296 32 (by decide +kernel)
private theorem signRange67328 : Checked (pieceOK sweep) 67328 67360 :=
  checked_range _ 67328 32 (by decide +kernel)
private theorem signRange67360 : Checked (pieceOK sweep) 67360 67392 :=
  checked_range _ 67360 32 (by decide +kernel)
private theorem signRange67392 : Checked (pieceOK sweep) 67392 67424 :=
  checked_range _ 67392 32 (by decide +kernel)
private theorem signRange67424 : Checked (pieceOK sweep) 67424 67456 :=
  checked_range _ 67424 32 (by decide +kernel)
private theorem signRange67456 : Checked (pieceOK sweep) 67456 67488 :=
  checked_range _ 67456 32 (by decide +kernel)
private theorem signRange67488 : Checked (pieceOK sweep) 67488 67520 :=
  checked_range _ 67488 32 (by decide +kernel)
private theorem signRange67520 : Checked (pieceOK sweep) 67520 67552 :=
  checked_range _ 67520 32 (by decide +kernel)
private theorem signRange67552 : Checked (pieceOK sweep) 67552 67584 :=
  checked_range _ 67552 32 (by decide +kernel)
theorem signBlock65 : Checked (pieceOK sweep) 66560 67584 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange66560 signRange66592) (Sweep.Checked.join signRange66624 signRange66656)) (Sweep.Checked.join (Sweep.Checked.join signRange66688 signRange66720) (Sweep.Checked.join signRange66752 signRange66784))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange66816 signRange66848) (Sweep.Checked.join signRange66880 signRange66912)) (Sweep.Checked.join (Sweep.Checked.join signRange66944 signRange66976) (Sweep.Checked.join signRange67008 signRange67040)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange67072 signRange67104) (Sweep.Checked.join signRange67136 signRange67168)) (Sweep.Checked.join (Sweep.Checked.join signRange67200 signRange67232) (Sweep.Checked.join signRange67264 signRange67296))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange67328 signRange67360) (Sweep.Checked.join signRange67392 signRange67424)) (Sweep.Checked.join (Sweep.Checked.join signRange67456 signRange67488) (Sweep.Checked.join signRange67520 signRange67552)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
