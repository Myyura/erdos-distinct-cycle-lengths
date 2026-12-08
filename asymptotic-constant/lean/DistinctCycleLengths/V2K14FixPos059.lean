module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange60416 : Checked (pieceOK sweep) 60416 60448 :=
  checked_range _ 60416 32 (by decide +kernel)
private theorem signRange60448 : Checked (pieceOK sweep) 60448 60480 :=
  checked_range _ 60448 32 (by decide +kernel)
private theorem signRange60480 : Checked (pieceOK sweep) 60480 60512 :=
  checked_range _ 60480 32 (by decide +kernel)
private theorem signRange60512 : Checked (pieceOK sweep) 60512 60544 :=
  checked_range _ 60512 32 (by decide +kernel)
private theorem signRange60544 : Checked (pieceOK sweep) 60544 60576 :=
  checked_range _ 60544 32 (by decide +kernel)
private theorem signRange60576 : Checked (pieceOK sweep) 60576 60608 :=
  checked_range _ 60576 32 (by decide +kernel)
private theorem signRange60608 : Checked (pieceOK sweep) 60608 60640 :=
  checked_range _ 60608 32 (by decide +kernel)
private theorem signRange60640 : Checked (pieceOK sweep) 60640 60672 :=
  checked_range _ 60640 32 (by decide +kernel)
private theorem signRange60672 : Checked (pieceOK sweep) 60672 60704 :=
  checked_range _ 60672 32 (by decide +kernel)
private theorem signRange60704 : Checked (pieceOK sweep) 60704 60736 :=
  checked_range _ 60704 32 (by decide +kernel)
private theorem signRange60736 : Checked (pieceOK sweep) 60736 60768 :=
  checked_range _ 60736 32 (by decide +kernel)
private theorem signRange60768 : Checked (pieceOK sweep) 60768 60800 :=
  checked_range _ 60768 32 (by decide +kernel)
private theorem signRange60800 : Checked (pieceOK sweep) 60800 60832 :=
  checked_range _ 60800 32 (by decide +kernel)
private theorem signRange60832 : Checked (pieceOK sweep) 60832 60864 :=
  checked_range _ 60832 32 (by decide +kernel)
private theorem signRange60864 : Checked (pieceOK sweep) 60864 60896 :=
  checked_range _ 60864 32 (by decide +kernel)
private theorem signRange60896 : Checked (pieceOK sweep) 60896 60928 :=
  checked_range _ 60896 32 (by decide +kernel)
private theorem signRange60928 : Checked (pieceOK sweep) 60928 60960 :=
  checked_range _ 60928 32 (by decide +kernel)
private theorem signRange60960 : Checked (pieceOK sweep) 60960 60992 :=
  checked_range _ 60960 32 (by decide +kernel)
private theorem signRange60992 : Checked (pieceOK sweep) 60992 61024 :=
  checked_range _ 60992 32 (by decide +kernel)
private theorem signRange61024 : Checked (pieceOK sweep) 61024 61056 :=
  checked_range _ 61024 32 (by decide +kernel)
private theorem signRange61056 : Checked (pieceOK sweep) 61056 61088 :=
  checked_range _ 61056 32 (by decide +kernel)
private theorem signRange61088 : Checked (pieceOK sweep) 61088 61120 :=
  checked_range _ 61088 32 (by decide +kernel)
private theorem signRange61120 : Checked (pieceOK sweep) 61120 61152 :=
  checked_range _ 61120 32 (by decide +kernel)
private theorem signRange61152 : Checked (pieceOK sweep) 61152 61184 :=
  checked_range _ 61152 32 (by decide +kernel)
private theorem signRange61184 : Checked (pieceOK sweep) 61184 61216 :=
  checked_range _ 61184 32 (by decide +kernel)
private theorem signRange61216 : Checked (pieceOK sweep) 61216 61248 :=
  checked_range _ 61216 32 (by decide +kernel)
private theorem signRange61248 : Checked (pieceOK sweep) 61248 61280 :=
  checked_range _ 61248 32 (by decide +kernel)
private theorem signRange61280 : Checked (pieceOK sweep) 61280 61312 :=
  checked_range _ 61280 32 (by decide +kernel)
private theorem signRange61312 : Checked (pieceOK sweep) 61312 61344 :=
  checked_range _ 61312 32 (by decide +kernel)
private theorem signRange61344 : Checked (pieceOK sweep) 61344 61376 :=
  checked_range _ 61344 32 (by decide +kernel)
private theorem signRange61376 : Checked (pieceOK sweep) 61376 61408 :=
  checked_range _ 61376 32 (by decide +kernel)
private theorem signRange61408 : Checked (pieceOK sweep) 61408 61440 :=
  checked_range _ 61408 32 (by decide +kernel)
theorem signBlock59 : Checked (pieceOK sweep) 60416 61440 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange60416 signRange60448) (Sweep.Checked.join signRange60480 signRange60512)) (Sweep.Checked.join (Sweep.Checked.join signRange60544 signRange60576) (Sweep.Checked.join signRange60608 signRange60640))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange60672 signRange60704) (Sweep.Checked.join signRange60736 signRange60768)) (Sweep.Checked.join (Sweep.Checked.join signRange60800 signRange60832) (Sweep.Checked.join signRange60864 signRange60896)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange60928 signRange60960) (Sweep.Checked.join signRange60992 signRange61024)) (Sweep.Checked.join (Sweep.Checked.join signRange61056 signRange61088) (Sweep.Checked.join signRange61120 signRange61152))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange61184 signRange61216) (Sweep.Checked.join signRange61248 signRange61280)) (Sweep.Checked.join (Sweep.Checked.join signRange61312 signRange61344) (Sweep.Checked.join signRange61376 signRange61408)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
