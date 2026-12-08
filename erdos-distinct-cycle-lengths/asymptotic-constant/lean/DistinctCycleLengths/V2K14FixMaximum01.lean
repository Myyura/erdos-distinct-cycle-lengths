module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange1024 : Checked (rawOK sweep capLookup) 1024 1056 :=
  checked_range _ 1024 32 (by decide +kernel)
private theorem maximumRange1056 : Checked (rawOK sweep capLookup) 1056 1088 :=
  checked_range _ 1056 32 (by decide +kernel)
private theorem maximumRange1088 : Checked (rawOK sweep capLookup) 1088 1120 :=
  checked_range _ 1088 32 (by decide +kernel)
private theorem maximumRange1120 : Checked (rawOK sweep capLookup) 1120 1152 :=
  checked_range _ 1120 32 (by decide +kernel)
private theorem maximumRange1152 : Checked (rawOK sweep capLookup) 1152 1184 :=
  checked_range _ 1152 32 (by decide +kernel)
private theorem maximumRange1184 : Checked (rawOK sweep capLookup) 1184 1216 :=
  checked_range _ 1184 32 (by decide +kernel)
private theorem maximumRange1216 : Checked (rawOK sweep capLookup) 1216 1248 :=
  checked_range _ 1216 32 (by decide +kernel)
private theorem maximumRange1248 : Checked (rawOK sweep capLookup) 1248 1280 :=
  checked_range _ 1248 32 (by decide +kernel)
private theorem maximumRange1280 : Checked (rawOK sweep capLookup) 1280 1312 :=
  checked_range _ 1280 32 (by decide +kernel)
private theorem maximumRange1312 : Checked (rawOK sweep capLookup) 1312 1344 :=
  checked_range _ 1312 32 (by decide +kernel)
private theorem maximumRange1344 : Checked (rawOK sweep capLookup) 1344 1376 :=
  checked_range _ 1344 32 (by decide +kernel)
private theorem maximumRange1376 : Checked (rawOK sweep capLookup) 1376 1408 :=
  checked_range _ 1376 32 (by decide +kernel)
private theorem maximumRange1408 : Checked (rawOK sweep capLookup) 1408 1440 :=
  checked_range _ 1408 32 (by decide +kernel)
private theorem maximumRange1440 : Checked (rawOK sweep capLookup) 1440 1472 :=
  checked_range _ 1440 32 (by decide +kernel)
private theorem maximumRange1472 : Checked (rawOK sweep capLookup) 1472 1504 :=
  checked_range _ 1472 32 (by decide +kernel)
private theorem maximumRange1504 : Checked (rawOK sweep capLookup) 1504 1536 :=
  checked_range _ 1504 32 (by decide +kernel)
private theorem maximumRange1536 : Checked (rawOK sweep capLookup) 1536 1568 :=
  checked_range _ 1536 32 (by decide +kernel)
private theorem maximumRange1568 : Checked (rawOK sweep capLookup) 1568 1600 :=
  checked_range _ 1568 32 (by decide +kernel)
private theorem maximumRange1600 : Checked (rawOK sweep capLookup) 1600 1632 :=
  checked_range _ 1600 32 (by decide +kernel)
private theorem maximumRange1632 : Checked (rawOK sweep capLookup) 1632 1664 :=
  checked_range _ 1632 32 (by decide +kernel)
private theorem maximumRange1664 : Checked (rawOK sweep capLookup) 1664 1696 :=
  checked_range _ 1664 32 (by decide +kernel)
private theorem maximumRange1696 : Checked (rawOK sweep capLookup) 1696 1728 :=
  checked_range _ 1696 32 (by decide +kernel)
private theorem maximumRange1728 : Checked (rawOK sweep capLookup) 1728 1760 :=
  checked_range _ 1728 32 (by decide +kernel)
private theorem maximumRange1760 : Checked (rawOK sweep capLookup) 1760 1792 :=
  checked_range _ 1760 32 (by decide +kernel)
private theorem maximumRange1792 : Checked (rawOK sweep capLookup) 1792 1824 :=
  checked_range _ 1792 32 (by decide +kernel)
private theorem maximumRange1824 : Checked (rawOK sweep capLookup) 1824 1856 :=
  checked_range _ 1824 32 (by decide +kernel)
private theorem maximumRange1856 : Checked (rawOK sweep capLookup) 1856 1888 :=
  checked_range _ 1856 32 (by decide +kernel)
private theorem maximumRange1888 : Checked (rawOK sweep capLookup) 1888 1920 :=
  checked_range _ 1888 32 (by decide +kernel)
private theorem maximumRange1920 : Checked (rawOK sweep capLookup) 1920 1952 :=
  checked_range _ 1920 32 (by decide +kernel)
private theorem maximumRange1952 : Checked (rawOK sweep capLookup) 1952 1984 :=
  checked_range _ 1952 32 (by decide +kernel)
private theorem maximumRange1984 : Checked (rawOK sweep capLookup) 1984 2016 :=
  checked_range _ 1984 32 (by decide +kernel)
private theorem maximumRange2016 : Checked (rawOK sweep capLookup) 2016 2048 :=
  checked_range _ 2016 32 (by decide +kernel)
theorem maximum1 : Checked (rawOK sweep capLookup) 1024 2048 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange1024 maximumRange1056) (Sweep.Checked.join maximumRange1088 maximumRange1120)) (Sweep.Checked.join (Sweep.Checked.join maximumRange1152 maximumRange1184) (Sweep.Checked.join maximumRange1216 maximumRange1248))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange1280 maximumRange1312) (Sweep.Checked.join maximumRange1344 maximumRange1376)) (Sweep.Checked.join (Sweep.Checked.join maximumRange1408 maximumRange1440) (Sweep.Checked.join maximumRange1472 maximumRange1504)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange1536 maximumRange1568) (Sweep.Checked.join maximumRange1600 maximumRange1632)) (Sweep.Checked.join (Sweep.Checked.join maximumRange1664 maximumRange1696) (Sweep.Checked.join maximumRange1728 maximumRange1760))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange1792 maximumRange1824) (Sweep.Checked.join maximumRange1856 maximumRange1888)) (Sweep.Checked.join (Sweep.Checked.join maximumRange1920 maximumRange1952) (Sweep.Checked.join maximumRange1984 maximumRange2016)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
