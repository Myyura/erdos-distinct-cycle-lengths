module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange1024 : Checked (pieceOK sweep) 1024 1056 :=
  checked_range _ 1024 32 (by decide +kernel)
private theorem signRange1056 : Checked (pieceOK sweep) 1056 1088 :=
  checked_range _ 1056 32 (by decide +kernel)
private theorem signRange1088 : Checked (pieceOK sweep) 1088 1120 :=
  checked_range _ 1088 32 (by decide +kernel)
private theorem signRange1120 : Checked (pieceOK sweep) 1120 1152 :=
  checked_range _ 1120 32 (by decide +kernel)
private theorem signRange1152 : Checked (pieceOK sweep) 1152 1184 :=
  checked_range _ 1152 32 (by decide +kernel)
private theorem signRange1184 : Checked (pieceOK sweep) 1184 1216 :=
  checked_range _ 1184 32 (by decide +kernel)
private theorem signRange1216 : Checked (pieceOK sweep) 1216 1248 :=
  checked_range _ 1216 32 (by decide +kernel)
private theorem signRange1248 : Checked (pieceOK sweep) 1248 1280 :=
  checked_range _ 1248 32 (by decide +kernel)
private theorem signRange1280 : Checked (pieceOK sweep) 1280 1312 :=
  checked_range _ 1280 32 (by decide +kernel)
private theorem signRange1312 : Checked (pieceOK sweep) 1312 1344 :=
  checked_range _ 1312 32 (by decide +kernel)
private theorem signRange1344 : Checked (pieceOK sweep) 1344 1376 :=
  checked_range _ 1344 32 (by decide +kernel)
private theorem signRange1376 : Checked (pieceOK sweep) 1376 1408 :=
  checked_range _ 1376 32 (by decide +kernel)
private theorem signRange1408 : Checked (pieceOK sweep) 1408 1440 :=
  checked_range _ 1408 32 (by decide +kernel)
private theorem signRange1440 : Checked (pieceOK sweep) 1440 1472 :=
  checked_range _ 1440 32 (by decide +kernel)
private theorem signRange1472 : Checked (pieceOK sweep) 1472 1504 :=
  checked_range _ 1472 32 (by decide +kernel)
private theorem signRange1504 : Checked (pieceOK sweep) 1504 1536 :=
  checked_range _ 1504 32 (by decide +kernel)
private theorem signRange1536 : Checked (pieceOK sweep) 1536 1568 :=
  checked_range _ 1536 32 (by decide +kernel)
private theorem signRange1568 : Checked (pieceOK sweep) 1568 1600 :=
  checked_range _ 1568 32 (by decide +kernel)
private theorem signRange1600 : Checked (pieceOK sweep) 1600 1632 :=
  checked_range _ 1600 32 (by decide +kernel)
private theorem signRange1632 : Checked (pieceOK sweep) 1632 1664 :=
  checked_range _ 1632 32 (by decide +kernel)
private theorem signRange1664 : Checked (pieceOK sweep) 1664 1696 :=
  checked_range _ 1664 32 (by decide +kernel)
private theorem signRange1696 : Checked (pieceOK sweep) 1696 1728 :=
  checked_range _ 1696 32 (by decide +kernel)
private theorem signRange1728 : Checked (pieceOK sweep) 1728 1760 :=
  checked_range _ 1728 32 (by decide +kernel)
private theorem signRange1760 : Checked (pieceOK sweep) 1760 1792 :=
  checked_range _ 1760 32 (by decide +kernel)
private theorem signRange1792 : Checked (pieceOK sweep) 1792 1824 :=
  checked_range _ 1792 32 (by decide +kernel)
private theorem signRange1824 : Checked (pieceOK sweep) 1824 1856 :=
  checked_range _ 1824 32 (by decide +kernel)
private theorem signRange1856 : Checked (pieceOK sweep) 1856 1888 :=
  checked_range _ 1856 32 (by decide +kernel)
private theorem signRange1888 : Checked (pieceOK sweep) 1888 1920 :=
  checked_range _ 1888 32 (by decide +kernel)
private theorem signRange1920 : Checked (pieceOK sweep) 1920 1952 :=
  checked_range _ 1920 32 (by decide +kernel)
private theorem signRange1952 : Checked (pieceOK sweep) 1952 1984 :=
  checked_range _ 1952 32 (by decide +kernel)
private theorem signRange1984 : Checked (pieceOK sweep) 1984 2016 :=
  checked_range _ 1984 32 (by decide +kernel)
private theorem signRange2016 : Checked (pieceOK sweep) 2016 2048 :=
  checked_range _ 2016 32 (by decide +kernel)
theorem signBlock1 : Checked (pieceOK sweep) 1024 2048 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange1024 signRange1056) (Sweep.Checked.join signRange1088 signRange1120)) (Sweep.Checked.join (Sweep.Checked.join signRange1152 signRange1184) (Sweep.Checked.join signRange1216 signRange1248))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange1280 signRange1312) (Sweep.Checked.join signRange1344 signRange1376)) (Sweep.Checked.join (Sweep.Checked.join signRange1408 signRange1440) (Sweep.Checked.join signRange1472 signRange1504)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange1536 signRange1568) (Sweep.Checked.join signRange1600 signRange1632)) (Sweep.Checked.join (Sweep.Checked.join signRange1664 signRange1696) (Sweep.Checked.join signRange1728 signRange1760))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange1792 signRange1824) (Sweep.Checked.join signRange1856 signRange1888)) (Sweep.Checked.join (Sweep.Checked.join signRange1920 signRange1952) (Sweep.Checked.join signRange1984 signRange2016)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
