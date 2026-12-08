module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange69632 : Checked (pieceOK sweep) 69632 69664 :=
  checked_range _ 69632 32 (by decide +kernel)
private theorem signRange69664 : Checked (pieceOK sweep) 69664 69696 :=
  checked_range _ 69664 32 (by decide +kernel)
private theorem signRange69696 : Checked (pieceOK sweep) 69696 69728 :=
  checked_range _ 69696 32 (by decide +kernel)
private theorem signRange69728 : Checked (pieceOK sweep) 69728 69760 :=
  checked_range _ 69728 32 (by decide +kernel)
private theorem signRange69760 : Checked (pieceOK sweep) 69760 69792 :=
  checked_range _ 69760 32 (by decide +kernel)
private theorem signRange69792 : Checked (pieceOK sweep) 69792 69824 :=
  checked_range _ 69792 32 (by decide +kernel)
private theorem signRange69824 : Checked (pieceOK sweep) 69824 69856 :=
  checked_range _ 69824 32 (by decide +kernel)
private theorem signRange69856 : Checked (pieceOK sweep) 69856 69888 :=
  checked_range _ 69856 32 (by decide +kernel)
private theorem signRange69888 : Checked (pieceOK sweep) 69888 69920 :=
  checked_range _ 69888 32 (by decide +kernel)
private theorem signRange69920 : Checked (pieceOK sweep) 69920 69952 :=
  checked_range _ 69920 32 (by decide +kernel)
private theorem signRange69952 : Checked (pieceOK sweep) 69952 69984 :=
  checked_range _ 69952 32 (by decide +kernel)
private theorem signRange69984 : Checked (pieceOK sweep) 69984 70016 :=
  checked_range _ 69984 32 (by decide +kernel)
private theorem signRange70016 : Checked (pieceOK sweep) 70016 70048 :=
  checked_range _ 70016 32 (by decide +kernel)
private theorem signRange70048 : Checked (pieceOK sweep) 70048 70080 :=
  checked_range _ 70048 32 (by decide +kernel)
private theorem signRange70080 : Checked (pieceOK sweep) 70080 70112 :=
  checked_range _ 70080 32 (by decide +kernel)
private theorem signRange70112 : Checked (pieceOK sweep) 70112 70144 :=
  checked_range _ 70112 32 (by decide +kernel)
private theorem signRange70144 : Checked (pieceOK sweep) 70144 70176 :=
  checked_range _ 70144 32 (by decide +kernel)
private theorem signRange70176 : Checked (pieceOK sweep) 70176 70208 :=
  checked_range _ 70176 32 (by decide +kernel)
private theorem signRange70208 : Checked (pieceOK sweep) 70208 70240 :=
  checked_range _ 70208 32 (by decide +kernel)
private theorem signRange70240 : Checked (pieceOK sweep) 70240 70272 :=
  checked_range _ 70240 32 (by decide +kernel)
private theorem signRange70272 : Checked (pieceOK sweep) 70272 70304 :=
  checked_range _ 70272 32 (by decide +kernel)
private theorem signRange70304 : Checked (pieceOK sweep) 70304 70336 :=
  checked_range _ 70304 32 (by decide +kernel)
private theorem signRange70336 : Checked (pieceOK sweep) 70336 70368 :=
  checked_range _ 70336 32 (by decide +kernel)
private theorem signRange70368 : Checked (pieceOK sweep) 70368 70400 :=
  checked_range _ 70368 32 (by decide +kernel)
private theorem signRange70400 : Checked (pieceOK sweep) 70400 70432 :=
  checked_range _ 70400 32 (by decide +kernel)
private theorem signRange70432 : Checked (pieceOK sweep) 70432 70464 :=
  checked_range _ 70432 32 (by decide +kernel)
private theorem signRange70464 : Checked (pieceOK sweep) 70464 70496 :=
  checked_range _ 70464 32 (by decide +kernel)
private theorem signRange70496 : Checked (pieceOK sweep) 70496 70528 :=
  checked_range _ 70496 32 (by decide +kernel)
private theorem signRange70528 : Checked (pieceOK sweep) 70528 70560 :=
  checked_range _ 70528 32 (by decide +kernel)
private theorem signRange70560 : Checked (pieceOK sweep) 70560 70592 :=
  checked_range _ 70560 32 (by decide +kernel)
private theorem signRange70592 : Checked (pieceOK sweep) 70592 70624 :=
  checked_range _ 70592 32 (by decide +kernel)
private theorem signRange70624 : Checked (pieceOK sweep) 70624 70656 :=
  checked_range _ 70624 32 (by decide +kernel)
theorem signBlock68 : Checked (pieceOK sweep) 69632 70656 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange69632 signRange69664) (Sweep.Checked.join signRange69696 signRange69728)) (Sweep.Checked.join (Sweep.Checked.join signRange69760 signRange69792) (Sweep.Checked.join signRange69824 signRange69856))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange69888 signRange69920) (Sweep.Checked.join signRange69952 signRange69984)) (Sweep.Checked.join (Sweep.Checked.join signRange70016 signRange70048) (Sweep.Checked.join signRange70080 signRange70112)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange70144 signRange70176) (Sweep.Checked.join signRange70208 signRange70240)) (Sweep.Checked.join (Sweep.Checked.join signRange70272 signRange70304) (Sweep.Checked.join signRange70336 signRange70368))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange70400 signRange70432) (Sweep.Checked.join signRange70464 signRange70496)) (Sweep.Checked.join (Sweep.Checked.join signRange70528 signRange70560) (Sweep.Checked.join signRange70592 signRange70624)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
