module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange77824 : Checked (pieceOK sweep) 77824 77856 :=
  checked_range _ 77824 32 (by decide +kernel)
private theorem signRange77856 : Checked (pieceOK sweep) 77856 77888 :=
  checked_range _ 77856 32 (by decide +kernel)
private theorem signRange77888 : Checked (pieceOK sweep) 77888 77920 :=
  checked_range _ 77888 32 (by decide +kernel)
private theorem signRange77920 : Checked (pieceOK sweep) 77920 77952 :=
  checked_range _ 77920 32 (by decide +kernel)
private theorem signRange77952 : Checked (pieceOK sweep) 77952 77984 :=
  checked_range _ 77952 32 (by decide +kernel)
private theorem signRange77984 : Checked (pieceOK sweep) 77984 78016 :=
  checked_range _ 77984 32 (by decide +kernel)
private theorem signRange78016 : Checked (pieceOK sweep) 78016 78048 :=
  checked_range _ 78016 32 (by decide +kernel)
private theorem signRange78048 : Checked (pieceOK sweep) 78048 78080 :=
  checked_range _ 78048 32 (by decide +kernel)
private theorem signRange78080 : Checked (pieceOK sweep) 78080 78112 :=
  checked_range _ 78080 32 (by decide +kernel)
private theorem signRange78112 : Checked (pieceOK sweep) 78112 78144 :=
  checked_range _ 78112 32 (by decide +kernel)
private theorem signRange78144 : Checked (pieceOK sweep) 78144 78176 :=
  checked_range _ 78144 32 (by decide +kernel)
private theorem signRange78176 : Checked (pieceOK sweep) 78176 78208 :=
  checked_range _ 78176 32 (by decide +kernel)
private theorem signRange78208 : Checked (pieceOK sweep) 78208 78240 :=
  checked_range _ 78208 32 (by decide +kernel)
private theorem signRange78240 : Checked (pieceOK sweep) 78240 78272 :=
  checked_range _ 78240 32 (by decide +kernel)
private theorem signRange78272 : Checked (pieceOK sweep) 78272 78304 :=
  checked_range _ 78272 32 (by decide +kernel)
private theorem signRange78304 : Checked (pieceOK sweep) 78304 78336 :=
  checked_range _ 78304 32 (by decide +kernel)
private theorem signRange78336 : Checked (pieceOK sweep) 78336 78368 :=
  checked_range _ 78336 32 (by decide +kernel)
private theorem signRange78368 : Checked (pieceOK sweep) 78368 78400 :=
  checked_range _ 78368 32 (by decide +kernel)
private theorem signRange78400 : Checked (pieceOK sweep) 78400 78432 :=
  checked_range _ 78400 32 (by decide +kernel)
private theorem signRange78432 : Checked (pieceOK sweep) 78432 78464 :=
  checked_range _ 78432 32 (by decide +kernel)
private theorem signRange78464 : Checked (pieceOK sweep) 78464 78496 :=
  checked_range _ 78464 32 (by decide +kernel)
private theorem signRange78496 : Checked (pieceOK sweep) 78496 78528 :=
  checked_range _ 78496 32 (by decide +kernel)
private theorem signRange78528 : Checked (pieceOK sweep) 78528 78560 :=
  checked_range _ 78528 32 (by decide +kernel)
private theorem signRange78560 : Checked (pieceOK sweep) 78560 78592 :=
  checked_range _ 78560 32 (by decide +kernel)
private theorem signRange78592 : Checked (pieceOK sweep) 78592 78624 :=
  checked_range _ 78592 32 (by decide +kernel)
private theorem signRange78624 : Checked (pieceOK sweep) 78624 78656 :=
  checked_range _ 78624 32 (by decide +kernel)
private theorem signRange78656 : Checked (pieceOK sweep) 78656 78688 :=
  checked_range _ 78656 32 (by decide +kernel)
private theorem signRange78688 : Checked (pieceOK sweep) 78688 78720 :=
  checked_range _ 78688 32 (by decide +kernel)
private theorem signRange78720 : Checked (pieceOK sweep) 78720 78752 :=
  checked_range _ 78720 32 (by decide +kernel)
private theorem signRange78752 : Checked (pieceOK sweep) 78752 78784 :=
  checked_range _ 78752 32 (by decide +kernel)
private theorem signRange78784 : Checked (pieceOK sweep) 78784 78816 :=
  checked_range _ 78784 32 (by decide +kernel)
private theorem signRange78816 : Checked (pieceOK sweep) 78816 78848 :=
  checked_range _ 78816 32 (by decide +kernel)
theorem signBlock76 : Checked (pieceOK sweep) 77824 78848 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange77824 signRange77856) (Sweep.Checked.join signRange77888 signRange77920)) (Sweep.Checked.join (Sweep.Checked.join signRange77952 signRange77984) (Sweep.Checked.join signRange78016 signRange78048))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange78080 signRange78112) (Sweep.Checked.join signRange78144 signRange78176)) (Sweep.Checked.join (Sweep.Checked.join signRange78208 signRange78240) (Sweep.Checked.join signRange78272 signRange78304)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange78336 signRange78368) (Sweep.Checked.join signRange78400 signRange78432)) (Sweep.Checked.join (Sweep.Checked.join signRange78464 signRange78496) (Sweep.Checked.join signRange78528 signRange78560))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange78592 signRange78624) (Sweep.Checked.join signRange78656 signRange78688)) (Sweep.Checked.join (Sweep.Checked.join signRange78720 signRange78752) (Sweep.Checked.join signRange78784 signRange78816)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
