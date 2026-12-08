module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange52224 : Checked (pieceOK sweep) 52224 52256 :=
  checked_range _ 52224 32 (by decide +kernel)
private theorem signRange52256 : Checked (pieceOK sweep) 52256 52288 :=
  checked_range _ 52256 32 (by decide +kernel)
private theorem signRange52288 : Checked (pieceOK sweep) 52288 52320 :=
  checked_range _ 52288 32 (by decide +kernel)
private theorem signRange52320 : Checked (pieceOK sweep) 52320 52352 :=
  checked_range _ 52320 32 (by decide +kernel)
private theorem signRange52352 : Checked (pieceOK sweep) 52352 52384 :=
  checked_range _ 52352 32 (by decide +kernel)
private theorem signRange52384 : Checked (pieceOK sweep) 52384 52416 :=
  checked_range _ 52384 32 (by decide +kernel)
private theorem signRange52416 : Checked (pieceOK sweep) 52416 52448 :=
  checked_range _ 52416 32 (by decide +kernel)
private theorem signRange52448 : Checked (pieceOK sweep) 52448 52480 :=
  checked_range _ 52448 32 (by decide +kernel)
private theorem signRange52480 : Checked (pieceOK sweep) 52480 52512 :=
  checked_range _ 52480 32 (by decide +kernel)
private theorem signRange52512 : Checked (pieceOK sweep) 52512 52544 :=
  checked_range _ 52512 32 (by decide +kernel)
private theorem signRange52544 : Checked (pieceOK sweep) 52544 52576 :=
  checked_range _ 52544 32 (by decide +kernel)
private theorem signRange52576 : Checked (pieceOK sweep) 52576 52608 :=
  checked_range _ 52576 32 (by decide +kernel)
private theorem signRange52608 : Checked (pieceOK sweep) 52608 52640 :=
  checked_range _ 52608 32 (by decide +kernel)
private theorem signRange52640 : Checked (pieceOK sweep) 52640 52672 :=
  checked_range _ 52640 32 (by decide +kernel)
private theorem signRange52672 : Checked (pieceOK sweep) 52672 52704 :=
  checked_range _ 52672 32 (by decide +kernel)
private theorem signRange52704 : Checked (pieceOK sweep) 52704 52736 :=
  checked_range _ 52704 32 (by decide +kernel)
private theorem signRange52736 : Checked (pieceOK sweep) 52736 52768 :=
  checked_range _ 52736 32 (by decide +kernel)
private theorem signRange52768 : Checked (pieceOK sweep) 52768 52800 :=
  checked_range _ 52768 32 (by decide +kernel)
private theorem signRange52800 : Checked (pieceOK sweep) 52800 52832 :=
  checked_range _ 52800 32 (by decide +kernel)
private theorem signRange52832 : Checked (pieceOK sweep) 52832 52864 :=
  checked_range _ 52832 32 (by decide +kernel)
private theorem signRange52864 : Checked (pieceOK sweep) 52864 52896 :=
  checked_range _ 52864 32 (by decide +kernel)
private theorem signRange52896 : Checked (pieceOK sweep) 52896 52928 :=
  checked_range _ 52896 32 (by decide +kernel)
private theorem signRange52928 : Checked (pieceOK sweep) 52928 52960 :=
  checked_range _ 52928 32 (by decide +kernel)
private theorem signRange52960 : Checked (pieceOK sweep) 52960 52992 :=
  checked_range _ 52960 32 (by decide +kernel)
private theorem signRange52992 : Checked (pieceOK sweep) 52992 53024 :=
  checked_range _ 52992 32 (by decide +kernel)
private theorem signRange53024 : Checked (pieceOK sweep) 53024 53056 :=
  checked_range _ 53024 32 (by decide +kernel)
private theorem signRange53056 : Checked (pieceOK sweep) 53056 53088 :=
  checked_range _ 53056 32 (by decide +kernel)
private theorem signRange53088 : Checked (pieceOK sweep) 53088 53120 :=
  checked_range _ 53088 32 (by decide +kernel)
private theorem signRange53120 : Checked (pieceOK sweep) 53120 53152 :=
  checked_range _ 53120 32 (by decide +kernel)
private theorem signRange53152 : Checked (pieceOK sweep) 53152 53184 :=
  checked_range _ 53152 32 (by decide +kernel)
private theorem signRange53184 : Checked (pieceOK sweep) 53184 53216 :=
  checked_range _ 53184 32 (by decide +kernel)
private theorem signRange53216 : Checked (pieceOK sweep) 53216 53248 :=
  checked_range _ 53216 32 (by decide +kernel)
theorem signBlock51 : Checked (pieceOK sweep) 52224 53248 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange52224 signRange52256) (Sweep.Checked.join signRange52288 signRange52320)) (Sweep.Checked.join (Sweep.Checked.join signRange52352 signRange52384) (Sweep.Checked.join signRange52416 signRange52448))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange52480 signRange52512) (Sweep.Checked.join signRange52544 signRange52576)) (Sweep.Checked.join (Sweep.Checked.join signRange52608 signRange52640) (Sweep.Checked.join signRange52672 signRange52704)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange52736 signRange52768) (Sweep.Checked.join signRange52800 signRange52832)) (Sweep.Checked.join (Sweep.Checked.join signRange52864 signRange52896) (Sweep.Checked.join signRange52928 signRange52960))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange52992 signRange53024) (Sweep.Checked.join signRange53056 signRange53088)) (Sweep.Checked.join (Sweep.Checked.join signRange53120 signRange53152) (Sweep.Checked.join signRange53184 signRange53216)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
