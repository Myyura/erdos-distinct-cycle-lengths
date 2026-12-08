module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixCaps

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem maximumRange5120 : Checked (rawOK sweep capLookup) 5120 5152 :=
  checked_range _ 5120 32 (by decide +kernel)
private theorem maximumRange5152 : Checked (rawOK sweep capLookup) 5152 5184 :=
  checked_range _ 5152 32 (by decide +kernel)
private theorem maximumRange5184 : Checked (rawOK sweep capLookup) 5184 5216 :=
  checked_range _ 5184 32 (by decide +kernel)
private theorem maximumRange5216 : Checked (rawOK sweep capLookup) 5216 5248 :=
  checked_range _ 5216 32 (by decide +kernel)
private theorem maximumRange5248 : Checked (rawOK sweep capLookup) 5248 5280 :=
  checked_range _ 5248 32 (by decide +kernel)
private theorem maximumRange5280 : Checked (rawOK sweep capLookup) 5280 5312 :=
  checked_range _ 5280 32 (by decide +kernel)
private theorem maximumRange5312 : Checked (rawOK sweep capLookup) 5312 5344 :=
  checked_range _ 5312 32 (by decide +kernel)
private theorem maximumRange5344 : Checked (rawOK sweep capLookup) 5344 5376 :=
  checked_range _ 5344 32 (by decide +kernel)
private theorem maximumRange5376 : Checked (rawOK sweep capLookup) 5376 5408 :=
  checked_range _ 5376 32 (by decide +kernel)
private theorem maximumRange5408 : Checked (rawOK sweep capLookup) 5408 5440 :=
  checked_range _ 5408 32 (by decide +kernel)
private theorem maximumRange5440 : Checked (rawOK sweep capLookup) 5440 5472 :=
  checked_range _ 5440 32 (by decide +kernel)
private theorem maximumRange5472 : Checked (rawOK sweep capLookup) 5472 5504 :=
  checked_range _ 5472 32 (by decide +kernel)
private theorem maximumRange5504 : Checked (rawOK sweep capLookup) 5504 5536 :=
  checked_range _ 5504 32 (by decide +kernel)
private theorem maximumRange5536 : Checked (rawOK sweep capLookup) 5536 5568 :=
  checked_range _ 5536 32 (by decide +kernel)
private theorem maximumRange5568 : Checked (rawOK sweep capLookup) 5568 5600 :=
  checked_range _ 5568 32 (by decide +kernel)
private theorem maximumRange5600 : Checked (rawOK sweep capLookup) 5600 5632 :=
  checked_range _ 5600 32 (by decide +kernel)
private theorem maximumRange5632 : Checked (rawOK sweep capLookup) 5632 5664 :=
  checked_range _ 5632 32 (by decide +kernel)
private theorem maximumRange5664 : Checked (rawOK sweep capLookup) 5664 5696 :=
  checked_range _ 5664 32 (by decide +kernel)
private theorem maximumRange5696 : Checked (rawOK sweep capLookup) 5696 5728 :=
  checked_range _ 5696 32 (by decide +kernel)
private theorem maximumRange5728 : Checked (rawOK sweep capLookup) 5728 5760 :=
  checked_range _ 5728 32 (by decide +kernel)
private theorem maximumRange5760 : Checked (rawOK sweep capLookup) 5760 5792 :=
  checked_range _ 5760 32 (by decide +kernel)
private theorem maximumRange5792 : Checked (rawOK sweep capLookup) 5792 5824 :=
  checked_range _ 5792 32 (by decide +kernel)
private theorem maximumRange5824 : Checked (rawOK sweep capLookup) 5824 5856 :=
  checked_range _ 5824 32 (by decide +kernel)
private theorem maximumRange5856 : Checked (rawOK sweep capLookup) 5856 5888 :=
  checked_range _ 5856 32 (by decide +kernel)
private theorem maximumRange5888 : Checked (rawOK sweep capLookup) 5888 5920 :=
  checked_range _ 5888 32 (by decide +kernel)
private theorem maximumRange5920 : Checked (rawOK sweep capLookup) 5920 5952 :=
  checked_range _ 5920 32 (by decide +kernel)
private theorem maximumRange5952 : Checked (rawOK sweep capLookup) 5952 5984 :=
  checked_range _ 5952 32 (by decide +kernel)
private theorem maximumRange5984 : Checked (rawOK sweep capLookup) 5984 6016 :=
  checked_range _ 5984 32 (by decide +kernel)
private theorem maximumRange6016 : Checked (rawOK sweep capLookup) 6016 6048 :=
  checked_range _ 6016 32 (by decide +kernel)
private theorem maximumRange6048 : Checked (rawOK sweep capLookup) 6048 6080 :=
  checked_range _ 6048 32 (by decide +kernel)
private theorem maximumRange6080 : Checked (rawOK sweep capLookup) 6080 6112 :=
  checked_range _ 6080 32 (by decide +kernel)
private theorem maximumRange6112 : Checked (rawOK sweep capLookup) 6112 6144 :=
  checked_range _ 6112 32 (by decide +kernel)
theorem maximum5 : Checked (rawOK sweep capLookup) 5120 6144 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange5120 maximumRange5152) (Sweep.Checked.join maximumRange5184 maximumRange5216)) (Sweep.Checked.join (Sweep.Checked.join maximumRange5248 maximumRange5280) (Sweep.Checked.join maximumRange5312 maximumRange5344))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange5376 maximumRange5408) (Sweep.Checked.join maximumRange5440 maximumRange5472)) (Sweep.Checked.join (Sweep.Checked.join maximumRange5504 maximumRange5536) (Sweep.Checked.join maximumRange5568 maximumRange5600)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange5632 maximumRange5664) (Sweep.Checked.join maximumRange5696 maximumRange5728)) (Sweep.Checked.join (Sweep.Checked.join maximumRange5760 maximumRange5792) (Sweep.Checked.join maximumRange5824 maximumRange5856))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join maximumRange5888 maximumRange5920) (Sweep.Checked.join maximumRange5952 maximumRange5984)) (Sweep.Checked.join (Sweep.Checked.join maximumRange6016 maximumRange6048) (Sweep.Checked.join maximumRange6080 maximumRange6112)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
