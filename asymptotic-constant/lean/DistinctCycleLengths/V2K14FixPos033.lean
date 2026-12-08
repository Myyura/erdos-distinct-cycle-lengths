module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange33792 : Checked (pieceOK sweep) 33792 33824 :=
  checked_range _ 33792 32 (by decide +kernel)
private theorem signRange33824 : Checked (pieceOK sweep) 33824 33856 :=
  checked_range _ 33824 32 (by decide +kernel)
private theorem signRange33856 : Checked (pieceOK sweep) 33856 33888 :=
  checked_range _ 33856 32 (by decide +kernel)
private theorem signRange33888 : Checked (pieceOK sweep) 33888 33920 :=
  checked_range _ 33888 32 (by decide +kernel)
private theorem signRange33920 : Checked (pieceOK sweep) 33920 33952 :=
  checked_range _ 33920 32 (by decide +kernel)
private theorem signRange33952 : Checked (pieceOK sweep) 33952 33984 :=
  checked_range _ 33952 32 (by decide +kernel)
private theorem signRange33984 : Checked (pieceOK sweep) 33984 34016 :=
  checked_range _ 33984 32 (by decide +kernel)
private theorem signRange34016 : Checked (pieceOK sweep) 34016 34048 :=
  checked_range _ 34016 32 (by decide +kernel)
private theorem signRange34048 : Checked (pieceOK sweep) 34048 34080 :=
  checked_range _ 34048 32 (by decide +kernel)
private theorem signRange34080 : Checked (pieceOK sweep) 34080 34112 :=
  checked_range _ 34080 32 (by decide +kernel)
private theorem signRange34112 : Checked (pieceOK sweep) 34112 34144 :=
  checked_range _ 34112 32 (by decide +kernel)
private theorem signRange34144 : Checked (pieceOK sweep) 34144 34176 :=
  checked_range _ 34144 32 (by decide +kernel)
private theorem signRange34176 : Checked (pieceOK sweep) 34176 34208 :=
  checked_range _ 34176 32 (by decide +kernel)
private theorem signRange34208 : Checked (pieceOK sweep) 34208 34240 :=
  checked_range _ 34208 32 (by decide +kernel)
private theorem signRange34240 : Checked (pieceOK sweep) 34240 34272 :=
  checked_range _ 34240 32 (by decide +kernel)
private theorem signRange34272 : Checked (pieceOK sweep) 34272 34304 :=
  checked_range _ 34272 32 (by decide +kernel)
private theorem signRange34304 : Checked (pieceOK sweep) 34304 34336 :=
  checked_range _ 34304 32 (by decide +kernel)
private theorem signRange34336 : Checked (pieceOK sweep) 34336 34368 :=
  checked_range _ 34336 32 (by decide +kernel)
private theorem signRange34368 : Checked (pieceOK sweep) 34368 34400 :=
  checked_range _ 34368 32 (by decide +kernel)
private theorem signRange34400 : Checked (pieceOK sweep) 34400 34432 :=
  checked_range _ 34400 32 (by decide +kernel)
private theorem signRange34432 : Checked (pieceOK sweep) 34432 34464 :=
  checked_range _ 34432 32 (by decide +kernel)
private theorem signRange34464 : Checked (pieceOK sweep) 34464 34496 :=
  checked_range _ 34464 32 (by decide +kernel)
private theorem signRange34496 : Checked (pieceOK sweep) 34496 34528 :=
  checked_range _ 34496 32 (by decide +kernel)
private theorem signRange34528 : Checked (pieceOK sweep) 34528 34560 :=
  checked_range _ 34528 32 (by decide +kernel)
private theorem signRange34560 : Checked (pieceOK sweep) 34560 34592 :=
  checked_range _ 34560 32 (by decide +kernel)
private theorem signRange34592 : Checked (pieceOK sweep) 34592 34624 :=
  checked_range _ 34592 32 (by decide +kernel)
private theorem signRange34624 : Checked (pieceOK sweep) 34624 34656 :=
  checked_range _ 34624 32 (by decide +kernel)
private theorem signRange34656 : Checked (pieceOK sweep) 34656 34688 :=
  checked_range _ 34656 32 (by decide +kernel)
private theorem signRange34688 : Checked (pieceOK sweep) 34688 34720 :=
  checked_range _ 34688 32 (by decide +kernel)
private theorem signRange34720 : Checked (pieceOK sweep) 34720 34752 :=
  checked_range _ 34720 32 (by decide +kernel)
private theorem signRange34752 : Checked (pieceOK sweep) 34752 34784 :=
  checked_range _ 34752 32 (by decide +kernel)
private theorem signRange34784 : Checked (pieceOK sweep) 34784 34816 :=
  checked_range _ 34784 32 (by decide +kernel)
theorem signBlock33 : Checked (pieceOK sweep) 33792 34816 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange33792 signRange33824) (Sweep.Checked.join signRange33856 signRange33888)) (Sweep.Checked.join (Sweep.Checked.join signRange33920 signRange33952) (Sweep.Checked.join signRange33984 signRange34016))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange34048 signRange34080) (Sweep.Checked.join signRange34112 signRange34144)) (Sweep.Checked.join (Sweep.Checked.join signRange34176 signRange34208) (Sweep.Checked.join signRange34240 signRange34272)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange34304 signRange34336) (Sweep.Checked.join signRange34368 signRange34400)) (Sweep.Checked.join (Sweep.Checked.join signRange34432 signRange34464) (Sweep.Checked.join signRange34496 signRange34528))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange34560 signRange34592) (Sweep.Checked.join signRange34624 signRange34656)) (Sweep.Checked.join (Sweep.Checked.join signRange34688 signRange34720) (Sweep.Checked.join signRange34752 signRange34784)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
