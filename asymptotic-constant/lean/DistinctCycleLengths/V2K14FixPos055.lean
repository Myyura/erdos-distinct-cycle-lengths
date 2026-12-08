module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange56320 : Checked (pieceOK sweep) 56320 56352 :=
  checked_range _ 56320 32 (by decide +kernel)
private theorem signRange56352 : Checked (pieceOK sweep) 56352 56384 :=
  checked_range _ 56352 32 (by decide +kernel)
private theorem signRange56384 : Checked (pieceOK sweep) 56384 56416 :=
  checked_range _ 56384 32 (by decide +kernel)
private theorem signRange56416 : Checked (pieceOK sweep) 56416 56448 :=
  checked_range _ 56416 32 (by decide +kernel)
private theorem signRange56448 : Checked (pieceOK sweep) 56448 56480 :=
  checked_range _ 56448 32 (by decide +kernel)
private theorem signRange56480 : Checked (pieceOK sweep) 56480 56512 :=
  checked_range _ 56480 32 (by decide +kernel)
private theorem signRange56512 : Checked (pieceOK sweep) 56512 56544 :=
  checked_range _ 56512 32 (by decide +kernel)
private theorem signRange56544 : Checked (pieceOK sweep) 56544 56576 :=
  checked_range _ 56544 32 (by decide +kernel)
private theorem signRange56576 : Checked (pieceOK sweep) 56576 56608 :=
  checked_range _ 56576 32 (by decide +kernel)
private theorem signRange56608 : Checked (pieceOK sweep) 56608 56640 :=
  checked_range _ 56608 32 (by decide +kernel)
private theorem signRange56640 : Checked (pieceOK sweep) 56640 56672 :=
  checked_range _ 56640 32 (by decide +kernel)
private theorem signRange56672 : Checked (pieceOK sweep) 56672 56704 :=
  checked_range _ 56672 32 (by decide +kernel)
private theorem signRange56704 : Checked (pieceOK sweep) 56704 56736 :=
  checked_range _ 56704 32 (by decide +kernel)
private theorem signRange56736 : Checked (pieceOK sweep) 56736 56768 :=
  checked_range _ 56736 32 (by decide +kernel)
private theorem signRange56768 : Checked (pieceOK sweep) 56768 56800 :=
  checked_range _ 56768 32 (by decide +kernel)
private theorem signRange56800 : Checked (pieceOK sweep) 56800 56832 :=
  checked_range _ 56800 32 (by decide +kernel)
private theorem signRange56832 : Checked (pieceOK sweep) 56832 56864 :=
  checked_range _ 56832 32 (by decide +kernel)
private theorem signRange56864 : Checked (pieceOK sweep) 56864 56896 :=
  checked_range _ 56864 32 (by decide +kernel)
private theorem signRange56896 : Checked (pieceOK sweep) 56896 56928 :=
  checked_range _ 56896 32 (by decide +kernel)
private theorem signRange56928 : Checked (pieceOK sweep) 56928 56960 :=
  checked_range _ 56928 32 (by decide +kernel)
private theorem signRange56960 : Checked (pieceOK sweep) 56960 56992 :=
  checked_range _ 56960 32 (by decide +kernel)
private theorem signRange56992 : Checked (pieceOK sweep) 56992 57024 :=
  checked_range _ 56992 32 (by decide +kernel)
private theorem signRange57024 : Checked (pieceOK sweep) 57024 57056 :=
  checked_range _ 57024 32 (by decide +kernel)
private theorem signRange57056 : Checked (pieceOK sweep) 57056 57088 :=
  checked_range _ 57056 32 (by decide +kernel)
private theorem signRange57088 : Checked (pieceOK sweep) 57088 57120 :=
  checked_range _ 57088 32 (by decide +kernel)
private theorem signRange57120 : Checked (pieceOK sweep) 57120 57152 :=
  checked_range _ 57120 32 (by decide +kernel)
private theorem signRange57152 : Checked (pieceOK sweep) 57152 57184 :=
  checked_range _ 57152 32 (by decide +kernel)
private theorem signRange57184 : Checked (pieceOK sweep) 57184 57216 :=
  checked_range _ 57184 32 (by decide +kernel)
private theorem signRange57216 : Checked (pieceOK sweep) 57216 57248 :=
  checked_range _ 57216 32 (by decide +kernel)
private theorem signRange57248 : Checked (pieceOK sweep) 57248 57280 :=
  checked_range _ 57248 32 (by decide +kernel)
private theorem signRange57280 : Checked (pieceOK sweep) 57280 57312 :=
  checked_range _ 57280 32 (by decide +kernel)
private theorem signRange57312 : Checked (pieceOK sweep) 57312 57344 :=
  checked_range _ 57312 32 (by decide +kernel)
theorem signBlock55 : Checked (pieceOK sweep) 56320 57344 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange56320 signRange56352) (Sweep.Checked.join signRange56384 signRange56416)) (Sweep.Checked.join (Sweep.Checked.join signRange56448 signRange56480) (Sweep.Checked.join signRange56512 signRange56544))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange56576 signRange56608) (Sweep.Checked.join signRange56640 signRange56672)) (Sweep.Checked.join (Sweep.Checked.join signRange56704 signRange56736) (Sweep.Checked.join signRange56768 signRange56800)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange56832 signRange56864) (Sweep.Checked.join signRange56896 signRange56928)) (Sweep.Checked.join (Sweep.Checked.join signRange56960 signRange56992) (Sweep.Checked.join signRange57024 signRange57056))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange57088 signRange57120) (Sweep.Checked.join signRange57152 signRange57184)) (Sweep.Checked.join (Sweep.Checked.join signRange57216 signRange57248) (Sweep.Checked.join signRange57280 signRange57312)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
