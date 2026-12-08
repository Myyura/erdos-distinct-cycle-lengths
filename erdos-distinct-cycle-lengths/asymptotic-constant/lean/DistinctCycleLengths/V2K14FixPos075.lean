module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange76800 : Checked (pieceOK sweep) 76800 76832 :=
  checked_range _ 76800 32 (by decide +kernel)
private theorem signRange76832 : Checked (pieceOK sweep) 76832 76864 :=
  checked_range _ 76832 32 (by decide +kernel)
private theorem signRange76864 : Checked (pieceOK sweep) 76864 76896 :=
  checked_range _ 76864 32 (by decide +kernel)
private theorem signRange76896 : Checked (pieceOK sweep) 76896 76928 :=
  checked_range _ 76896 32 (by decide +kernel)
private theorem signRange76928 : Checked (pieceOK sweep) 76928 76960 :=
  checked_range _ 76928 32 (by decide +kernel)
private theorem signRange76960 : Checked (pieceOK sweep) 76960 76992 :=
  checked_range _ 76960 32 (by decide +kernel)
private theorem signRange76992 : Checked (pieceOK sweep) 76992 77024 :=
  checked_range _ 76992 32 (by decide +kernel)
private theorem signRange77024 : Checked (pieceOK sweep) 77024 77056 :=
  checked_range _ 77024 32 (by decide +kernel)
private theorem signRange77056 : Checked (pieceOK sweep) 77056 77088 :=
  checked_range _ 77056 32 (by decide +kernel)
private theorem signRange77088 : Checked (pieceOK sweep) 77088 77120 :=
  checked_range _ 77088 32 (by decide +kernel)
private theorem signRange77120 : Checked (pieceOK sweep) 77120 77152 :=
  checked_range _ 77120 32 (by decide +kernel)
private theorem signRange77152 : Checked (pieceOK sweep) 77152 77184 :=
  checked_range _ 77152 32 (by decide +kernel)
private theorem signRange77184 : Checked (pieceOK sweep) 77184 77216 :=
  checked_range _ 77184 32 (by decide +kernel)
private theorem signRange77216 : Checked (pieceOK sweep) 77216 77248 :=
  checked_range _ 77216 32 (by decide +kernel)
private theorem signRange77248 : Checked (pieceOK sweep) 77248 77280 :=
  checked_range _ 77248 32 (by decide +kernel)
private theorem signRange77280 : Checked (pieceOK sweep) 77280 77312 :=
  checked_range _ 77280 32 (by decide +kernel)
private theorem signRange77312 : Checked (pieceOK sweep) 77312 77344 :=
  checked_range _ 77312 32 (by decide +kernel)
private theorem signRange77344 : Checked (pieceOK sweep) 77344 77376 :=
  checked_range _ 77344 32 (by decide +kernel)
private theorem signRange77376 : Checked (pieceOK sweep) 77376 77408 :=
  checked_range _ 77376 32 (by decide +kernel)
private theorem signRange77408 : Checked (pieceOK sweep) 77408 77440 :=
  checked_range _ 77408 32 (by decide +kernel)
private theorem signRange77440 : Checked (pieceOK sweep) 77440 77472 :=
  checked_range _ 77440 32 (by decide +kernel)
private theorem signRange77472 : Checked (pieceOK sweep) 77472 77504 :=
  checked_range _ 77472 32 (by decide +kernel)
private theorem signRange77504 : Checked (pieceOK sweep) 77504 77536 :=
  checked_range _ 77504 32 (by decide +kernel)
private theorem signRange77536 : Checked (pieceOK sweep) 77536 77568 :=
  checked_range _ 77536 32 (by decide +kernel)
private theorem signRange77568 : Checked (pieceOK sweep) 77568 77600 :=
  checked_range _ 77568 32 (by decide +kernel)
private theorem signRange77600 : Checked (pieceOK sweep) 77600 77632 :=
  checked_range _ 77600 32 (by decide +kernel)
private theorem signRange77632 : Checked (pieceOK sweep) 77632 77664 :=
  checked_range _ 77632 32 (by decide +kernel)
private theorem signRange77664 : Checked (pieceOK sweep) 77664 77696 :=
  checked_range _ 77664 32 (by decide +kernel)
private theorem signRange77696 : Checked (pieceOK sweep) 77696 77728 :=
  checked_range _ 77696 32 (by decide +kernel)
private theorem signRange77728 : Checked (pieceOK sweep) 77728 77760 :=
  checked_range _ 77728 32 (by decide +kernel)
private theorem signRange77760 : Checked (pieceOK sweep) 77760 77792 :=
  checked_range _ 77760 32 (by decide +kernel)
private theorem signRange77792 : Checked (pieceOK sweep) 77792 77824 :=
  checked_range _ 77792 32 (by decide +kernel)
theorem signBlock75 : Checked (pieceOK sweep) 76800 77824 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange76800 signRange76832) (Sweep.Checked.join signRange76864 signRange76896)) (Sweep.Checked.join (Sweep.Checked.join signRange76928 signRange76960) (Sweep.Checked.join signRange76992 signRange77024))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange77056 signRange77088) (Sweep.Checked.join signRange77120 signRange77152)) (Sweep.Checked.join (Sweep.Checked.join signRange77184 signRange77216) (Sweep.Checked.join signRange77248 signRange77280)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange77312 signRange77344) (Sweep.Checked.join signRange77376 signRange77408)) (Sweep.Checked.join (Sweep.Checked.join signRange77440 signRange77472) (Sweep.Checked.join signRange77504 signRange77536))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange77568 signRange77600) (Sweep.Checked.join signRange77632 signRange77664)) (Sweep.Checked.join (Sweep.Checked.join signRange77696 signRange77728) (Sweep.Checked.join signRange77760 signRange77792)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
