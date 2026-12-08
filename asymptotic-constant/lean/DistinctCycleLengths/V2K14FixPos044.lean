module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange45056 : Checked (pieceOK sweep) 45056 45088 :=
  checked_range _ 45056 32 (by decide +kernel)
private theorem signRange45088 : Checked (pieceOK sweep) 45088 45120 :=
  checked_range _ 45088 32 (by decide +kernel)
private theorem signRange45120 : Checked (pieceOK sweep) 45120 45152 :=
  checked_range _ 45120 32 (by decide +kernel)
private theorem signRange45152 : Checked (pieceOK sweep) 45152 45184 :=
  checked_range _ 45152 32 (by decide +kernel)
private theorem signRange45184 : Checked (pieceOK sweep) 45184 45216 :=
  checked_range _ 45184 32 (by decide +kernel)
private theorem signRange45216 : Checked (pieceOK sweep) 45216 45248 :=
  checked_range _ 45216 32 (by decide +kernel)
private theorem signRange45248 : Checked (pieceOK sweep) 45248 45280 :=
  checked_range _ 45248 32 (by decide +kernel)
private theorem signRange45280 : Checked (pieceOK sweep) 45280 45312 :=
  checked_range _ 45280 32 (by decide +kernel)
private theorem signRange45312 : Checked (pieceOK sweep) 45312 45344 :=
  checked_range _ 45312 32 (by decide +kernel)
private theorem signRange45344 : Checked (pieceOK sweep) 45344 45376 :=
  checked_range _ 45344 32 (by decide +kernel)
private theorem signRange45376 : Checked (pieceOK sweep) 45376 45408 :=
  checked_range _ 45376 32 (by decide +kernel)
private theorem signRange45408 : Checked (pieceOK sweep) 45408 45440 :=
  checked_range _ 45408 32 (by decide +kernel)
private theorem signRange45440 : Checked (pieceOK sweep) 45440 45472 :=
  checked_range _ 45440 32 (by decide +kernel)
private theorem signRange45472 : Checked (pieceOK sweep) 45472 45504 :=
  checked_range _ 45472 32 (by decide +kernel)
private theorem signRange45504 : Checked (pieceOK sweep) 45504 45536 :=
  checked_range _ 45504 32 (by decide +kernel)
private theorem signRange45536 : Checked (pieceOK sweep) 45536 45568 :=
  checked_range _ 45536 32 (by decide +kernel)
private theorem signRange45568 : Checked (pieceOK sweep) 45568 45600 :=
  checked_range _ 45568 32 (by decide +kernel)
private theorem signRange45600 : Checked (pieceOK sweep) 45600 45632 :=
  checked_range _ 45600 32 (by decide +kernel)
private theorem signRange45632 : Checked (pieceOK sweep) 45632 45664 :=
  checked_range _ 45632 32 (by decide +kernel)
private theorem signRange45664 : Checked (pieceOK sweep) 45664 45696 :=
  checked_range _ 45664 32 (by decide +kernel)
private theorem signRange45696 : Checked (pieceOK sweep) 45696 45728 :=
  checked_range _ 45696 32 (by decide +kernel)
private theorem signRange45728 : Checked (pieceOK sweep) 45728 45760 :=
  checked_range _ 45728 32 (by decide +kernel)
private theorem signRange45760 : Checked (pieceOK sweep) 45760 45792 :=
  checked_range _ 45760 32 (by decide +kernel)
private theorem signRange45792 : Checked (pieceOK sweep) 45792 45824 :=
  checked_range _ 45792 32 (by decide +kernel)
private theorem signRange45824 : Checked (pieceOK sweep) 45824 45856 :=
  checked_range _ 45824 32 (by decide +kernel)
private theorem signRange45856 : Checked (pieceOK sweep) 45856 45888 :=
  checked_range _ 45856 32 (by decide +kernel)
private theorem signRange45888 : Checked (pieceOK sweep) 45888 45920 :=
  checked_range _ 45888 32 (by decide +kernel)
private theorem signRange45920 : Checked (pieceOK sweep) 45920 45952 :=
  checked_range _ 45920 32 (by decide +kernel)
private theorem signRange45952 : Checked (pieceOK sweep) 45952 45984 :=
  checked_range _ 45952 32 (by decide +kernel)
private theorem signRange45984 : Checked (pieceOK sweep) 45984 46016 :=
  checked_range _ 45984 32 (by decide +kernel)
private theorem signRange46016 : Checked (pieceOK sweep) 46016 46048 :=
  checked_range _ 46016 32 (by decide +kernel)
private theorem signRange46048 : Checked (pieceOK sweep) 46048 46080 :=
  checked_range _ 46048 32 (by decide +kernel)
theorem signBlock44 : Checked (pieceOK sweep) 45056 46080 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange45056 signRange45088) (Sweep.Checked.join signRange45120 signRange45152)) (Sweep.Checked.join (Sweep.Checked.join signRange45184 signRange45216) (Sweep.Checked.join signRange45248 signRange45280))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange45312 signRange45344) (Sweep.Checked.join signRange45376 signRange45408)) (Sweep.Checked.join (Sweep.Checked.join signRange45440 signRange45472) (Sweep.Checked.join signRange45504 signRange45536)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange45568 signRange45600) (Sweep.Checked.join signRange45632 signRange45664)) (Sweep.Checked.join (Sweep.Checked.join signRange45696 signRange45728) (Sweep.Checked.join signRange45760 signRange45792))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange45824 signRange45856) (Sweep.Checked.join signRange45888 signRange45920)) (Sweep.Checked.join (Sweep.Checked.join signRange45952 signRange45984) (Sweep.Checked.join signRange46016 signRange46048)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
