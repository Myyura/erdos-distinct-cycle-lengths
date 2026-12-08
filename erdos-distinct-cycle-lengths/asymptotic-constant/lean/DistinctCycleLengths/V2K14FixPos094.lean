module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange96256 : Checked (pieceOK sweep) 96256 96288 :=
  checked_range _ 96256 32 (by decide +kernel)
private theorem signRange96288 : Checked (pieceOK sweep) 96288 96320 :=
  checked_range _ 96288 32 (by decide +kernel)
private theorem signRange96320 : Checked (pieceOK sweep) 96320 96352 :=
  checked_range _ 96320 32 (by decide +kernel)
private theorem signRange96352 : Checked (pieceOK sweep) 96352 96384 :=
  checked_range _ 96352 32 (by decide +kernel)
private theorem signRange96384 : Checked (pieceOK sweep) 96384 96416 :=
  checked_range _ 96384 32 (by decide +kernel)
private theorem signRange96416 : Checked (pieceOK sweep) 96416 96448 :=
  checked_range _ 96416 32 (by decide +kernel)
private theorem signRange96448 : Checked (pieceOK sweep) 96448 96480 :=
  checked_range _ 96448 32 (by decide +kernel)
private theorem signRange96480 : Checked (pieceOK sweep) 96480 96512 :=
  checked_range _ 96480 32 (by decide +kernel)
private theorem signRange96512 : Checked (pieceOK sweep) 96512 96544 :=
  checked_range _ 96512 32 (by decide +kernel)
private theorem signRange96544 : Checked (pieceOK sweep) 96544 96576 :=
  checked_range _ 96544 32 (by decide +kernel)
private theorem signRange96576 : Checked (pieceOK sweep) 96576 96608 :=
  checked_range _ 96576 32 (by decide +kernel)
private theorem signRange96608 : Checked (pieceOK sweep) 96608 96640 :=
  checked_range _ 96608 32 (by decide +kernel)
private theorem signRange96640 : Checked (pieceOK sweep) 96640 96672 :=
  checked_range _ 96640 32 (by decide +kernel)
private theorem signRange96672 : Checked (pieceOK sweep) 96672 96704 :=
  checked_range _ 96672 32 (by decide +kernel)
private theorem signRange96704 : Checked (pieceOK sweep) 96704 96736 :=
  checked_range _ 96704 32 (by decide +kernel)
private theorem signRange96736 : Checked (pieceOK sweep) 96736 96768 :=
  checked_range _ 96736 32 (by decide +kernel)
private theorem signRange96768 : Checked (pieceOK sweep) 96768 96800 :=
  checked_range _ 96768 32 (by decide +kernel)
private theorem signRange96800 : Checked (pieceOK sweep) 96800 96832 :=
  checked_range _ 96800 32 (by decide +kernel)
private theorem signRange96832 : Checked (pieceOK sweep) 96832 96864 :=
  checked_range _ 96832 32 (by decide +kernel)
private theorem signRange96864 : Checked (pieceOK sweep) 96864 96896 :=
  checked_range _ 96864 32 (by decide +kernel)
private theorem signRange96896 : Checked (pieceOK sweep) 96896 96928 :=
  checked_range _ 96896 32 (by decide +kernel)
private theorem signRange96928 : Checked (pieceOK sweep) 96928 96960 :=
  checked_range _ 96928 32 (by decide +kernel)
private theorem signRange96960 : Checked (pieceOK sweep) 96960 96992 :=
  checked_range _ 96960 32 (by decide +kernel)
private theorem signRange96992 : Checked (pieceOK sweep) 96992 97024 :=
  checked_range _ 96992 32 (by decide +kernel)
private theorem signRange97024 : Checked (pieceOK sweep) 97024 97056 :=
  checked_range _ 97024 32 (by decide +kernel)
private theorem signRange97056 : Checked (pieceOK sweep) 97056 97088 :=
  checked_range _ 97056 32 (by decide +kernel)
private theorem signRange97088 : Checked (pieceOK sweep) 97088 97120 :=
  checked_range _ 97088 32 (by decide +kernel)
private theorem signRange97120 : Checked (pieceOK sweep) 97120 97152 :=
  checked_range _ 97120 32 (by decide +kernel)
private theorem signRange97152 : Checked (pieceOK sweep) 97152 97184 :=
  checked_range _ 97152 32 (by decide +kernel)
private theorem signRange97184 : Checked (pieceOK sweep) 97184 97216 :=
  checked_range _ 97184 32 (by decide +kernel)
private theorem signRange97216 : Checked (pieceOK sweep) 97216 97248 :=
  checked_range _ 97216 32 (by decide +kernel)
private theorem signRange97248 : Checked (pieceOK sweep) 97248 97280 :=
  checked_range _ 97248 32 (by decide +kernel)
theorem signBlock94 : Checked (pieceOK sweep) 96256 97280 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange96256 signRange96288) (Sweep.Checked.join signRange96320 signRange96352)) (Sweep.Checked.join (Sweep.Checked.join signRange96384 signRange96416) (Sweep.Checked.join signRange96448 signRange96480))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange96512 signRange96544) (Sweep.Checked.join signRange96576 signRange96608)) (Sweep.Checked.join (Sweep.Checked.join signRange96640 signRange96672) (Sweep.Checked.join signRange96704 signRange96736)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange96768 signRange96800) (Sweep.Checked.join signRange96832 signRange96864)) (Sweep.Checked.join (Sweep.Checked.join signRange96896 signRange96928) (Sweep.Checked.join signRange96960 signRange96992))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange97024 signRange97056) (Sweep.Checked.join signRange97088 signRange97120)) (Sweep.Checked.join (Sweep.Checked.join signRange97152 signRange97184) (Sweep.Checked.join signRange97216 signRange97248)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
