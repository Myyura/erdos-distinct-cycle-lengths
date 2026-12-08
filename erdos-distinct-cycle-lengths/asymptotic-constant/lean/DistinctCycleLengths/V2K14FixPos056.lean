module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange57344 : Checked (pieceOK sweep) 57344 57376 :=
  checked_range _ 57344 32 (by decide +kernel)
private theorem signRange57376 : Checked (pieceOK sweep) 57376 57408 :=
  checked_range _ 57376 32 (by decide +kernel)
private theorem signRange57408 : Checked (pieceOK sweep) 57408 57440 :=
  checked_range _ 57408 32 (by decide +kernel)
private theorem signRange57440 : Checked (pieceOK sweep) 57440 57472 :=
  checked_range _ 57440 32 (by decide +kernel)
private theorem signRange57472 : Checked (pieceOK sweep) 57472 57504 :=
  checked_range _ 57472 32 (by decide +kernel)
private theorem signRange57504 : Checked (pieceOK sweep) 57504 57536 :=
  checked_range _ 57504 32 (by decide +kernel)
private theorem signRange57536 : Checked (pieceOK sweep) 57536 57568 :=
  checked_range _ 57536 32 (by decide +kernel)
private theorem signRange57568 : Checked (pieceOK sweep) 57568 57600 :=
  checked_range _ 57568 32 (by decide +kernel)
private theorem signRange57600 : Checked (pieceOK sweep) 57600 57632 :=
  checked_range _ 57600 32 (by decide +kernel)
private theorem signRange57632 : Checked (pieceOK sweep) 57632 57664 :=
  checked_range _ 57632 32 (by decide +kernel)
private theorem signRange57664 : Checked (pieceOK sweep) 57664 57696 :=
  checked_range _ 57664 32 (by decide +kernel)
private theorem signRange57696 : Checked (pieceOK sweep) 57696 57728 :=
  checked_range _ 57696 32 (by decide +kernel)
private theorem signRange57728 : Checked (pieceOK sweep) 57728 57760 :=
  checked_range _ 57728 32 (by decide +kernel)
private theorem signRange57760 : Checked (pieceOK sweep) 57760 57792 :=
  checked_range _ 57760 32 (by decide +kernel)
private theorem signRange57792 : Checked (pieceOK sweep) 57792 57824 :=
  checked_range _ 57792 32 (by decide +kernel)
private theorem signRange57824 : Checked (pieceOK sweep) 57824 57856 :=
  checked_range _ 57824 32 (by decide +kernel)
private theorem signRange57856 : Checked (pieceOK sweep) 57856 57888 :=
  checked_range _ 57856 32 (by decide +kernel)
private theorem signRange57888 : Checked (pieceOK sweep) 57888 57920 :=
  checked_range _ 57888 32 (by decide +kernel)
private theorem signRange57920 : Checked (pieceOK sweep) 57920 57952 :=
  checked_range _ 57920 32 (by decide +kernel)
private theorem signRange57952 : Checked (pieceOK sweep) 57952 57984 :=
  checked_range _ 57952 32 (by decide +kernel)
private theorem signRange57984 : Checked (pieceOK sweep) 57984 58016 :=
  checked_range _ 57984 32 (by decide +kernel)
private theorem signRange58016 : Checked (pieceOK sweep) 58016 58048 :=
  checked_range _ 58016 32 (by decide +kernel)
private theorem signRange58048 : Checked (pieceOK sweep) 58048 58080 :=
  checked_range _ 58048 32 (by decide +kernel)
private theorem signRange58080 : Checked (pieceOK sweep) 58080 58112 :=
  checked_range _ 58080 32 (by decide +kernel)
private theorem signRange58112 : Checked (pieceOK sweep) 58112 58144 :=
  checked_range _ 58112 32 (by decide +kernel)
private theorem signRange58144 : Checked (pieceOK sweep) 58144 58176 :=
  checked_range _ 58144 32 (by decide +kernel)
private theorem signRange58176 : Checked (pieceOK sweep) 58176 58208 :=
  checked_range _ 58176 32 (by decide +kernel)
private theorem signRange58208 : Checked (pieceOK sweep) 58208 58240 :=
  checked_range _ 58208 32 (by decide +kernel)
private theorem signRange58240 : Checked (pieceOK sweep) 58240 58272 :=
  checked_range _ 58240 32 (by decide +kernel)
private theorem signRange58272 : Checked (pieceOK sweep) 58272 58304 :=
  checked_range _ 58272 32 (by decide +kernel)
private theorem signRange58304 : Checked (pieceOK sweep) 58304 58336 :=
  checked_range _ 58304 32 (by decide +kernel)
private theorem signRange58336 : Checked (pieceOK sweep) 58336 58368 :=
  checked_range _ 58336 32 (by decide +kernel)
theorem signBlock56 : Checked (pieceOK sweep) 57344 58368 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange57344 signRange57376) (Sweep.Checked.join signRange57408 signRange57440)) (Sweep.Checked.join (Sweep.Checked.join signRange57472 signRange57504) (Sweep.Checked.join signRange57536 signRange57568))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange57600 signRange57632) (Sweep.Checked.join signRange57664 signRange57696)) (Sweep.Checked.join (Sweep.Checked.join signRange57728 signRange57760) (Sweep.Checked.join signRange57792 signRange57824)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange57856 signRange57888) (Sweep.Checked.join signRange57920 signRange57952)) (Sweep.Checked.join (Sweep.Checked.join signRange57984 signRange58016) (Sweep.Checked.join signRange58048 signRange58080))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange58112 signRange58144) (Sweep.Checked.join signRange58176 signRange58208)) (Sweep.Checked.join (Sweep.Checked.join signRange58240 signRange58272) (Sweep.Checked.join signRange58304 signRange58336)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
