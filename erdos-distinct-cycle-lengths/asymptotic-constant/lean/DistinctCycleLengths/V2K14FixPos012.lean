module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange12288 : Checked (pieceOK sweep) 12288 12320 :=
  checked_range _ 12288 32 (by decide +kernel)
private theorem signRange12320 : Checked (pieceOK sweep) 12320 12352 :=
  checked_range _ 12320 32 (by decide +kernel)
private theorem signRange12352 : Checked (pieceOK sweep) 12352 12384 :=
  checked_range _ 12352 32 (by decide +kernel)
private theorem signRange12384 : Checked (pieceOK sweep) 12384 12416 :=
  checked_range _ 12384 32 (by decide +kernel)
private theorem signRange12416 : Checked (pieceOK sweep) 12416 12448 :=
  checked_range _ 12416 32 (by decide +kernel)
private theorem signRange12448 : Checked (pieceOK sweep) 12448 12480 :=
  checked_range _ 12448 32 (by decide +kernel)
private theorem signRange12480 : Checked (pieceOK sweep) 12480 12512 :=
  checked_range _ 12480 32 (by decide +kernel)
private theorem signRange12512 : Checked (pieceOK sweep) 12512 12544 :=
  checked_range _ 12512 32 (by decide +kernel)
private theorem signRange12544 : Checked (pieceOK sweep) 12544 12576 :=
  checked_range _ 12544 32 (by decide +kernel)
private theorem signRange12576 : Checked (pieceOK sweep) 12576 12608 :=
  checked_range _ 12576 32 (by decide +kernel)
private theorem signRange12608 : Checked (pieceOK sweep) 12608 12640 :=
  checked_range _ 12608 32 (by decide +kernel)
private theorem signRange12640 : Checked (pieceOK sweep) 12640 12672 :=
  checked_range _ 12640 32 (by decide +kernel)
private theorem signRange12672 : Checked (pieceOK sweep) 12672 12704 :=
  checked_range _ 12672 32 (by decide +kernel)
private theorem signRange12704 : Checked (pieceOK sweep) 12704 12736 :=
  checked_range _ 12704 32 (by decide +kernel)
private theorem signRange12736 : Checked (pieceOK sweep) 12736 12768 :=
  checked_range _ 12736 32 (by decide +kernel)
private theorem signRange12768 : Checked (pieceOK sweep) 12768 12800 :=
  checked_range _ 12768 32 (by decide +kernel)
private theorem signRange12800 : Checked (pieceOK sweep) 12800 12832 :=
  checked_range _ 12800 32 (by decide +kernel)
private theorem signRange12832 : Checked (pieceOK sweep) 12832 12864 :=
  checked_range _ 12832 32 (by decide +kernel)
private theorem signRange12864 : Checked (pieceOK sweep) 12864 12896 :=
  checked_range _ 12864 32 (by decide +kernel)
private theorem signRange12896 : Checked (pieceOK sweep) 12896 12928 :=
  checked_range _ 12896 32 (by decide +kernel)
private theorem signRange12928 : Checked (pieceOK sweep) 12928 12960 :=
  checked_range _ 12928 32 (by decide +kernel)
private theorem signRange12960 : Checked (pieceOK sweep) 12960 12992 :=
  checked_range _ 12960 32 (by decide +kernel)
private theorem signRange12992 : Checked (pieceOK sweep) 12992 13024 :=
  checked_range _ 12992 32 (by decide +kernel)
private theorem signRange13024 : Checked (pieceOK sweep) 13024 13056 :=
  checked_range _ 13024 32 (by decide +kernel)
private theorem signRange13056 : Checked (pieceOK sweep) 13056 13088 :=
  checked_range _ 13056 32 (by decide +kernel)
private theorem signRange13088 : Checked (pieceOK sweep) 13088 13120 :=
  checked_range _ 13088 32 (by decide +kernel)
private theorem signRange13120 : Checked (pieceOK sweep) 13120 13152 :=
  checked_range _ 13120 32 (by decide +kernel)
private theorem signRange13152 : Checked (pieceOK sweep) 13152 13184 :=
  checked_range _ 13152 32 (by decide +kernel)
private theorem signRange13184 : Checked (pieceOK sweep) 13184 13216 :=
  checked_range _ 13184 32 (by decide +kernel)
private theorem signRange13216 : Checked (pieceOK sweep) 13216 13248 :=
  checked_range _ 13216 32 (by decide +kernel)
private theorem signRange13248 : Checked (pieceOK sweep) 13248 13280 :=
  checked_range _ 13248 32 (by decide +kernel)
private theorem signRange13280 : Checked (pieceOK sweep) 13280 13312 :=
  checked_range _ 13280 32 (by decide +kernel)
theorem signBlock12 : Checked (pieceOK sweep) 12288 13312 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange12288 signRange12320) (Sweep.Checked.join signRange12352 signRange12384)) (Sweep.Checked.join (Sweep.Checked.join signRange12416 signRange12448) (Sweep.Checked.join signRange12480 signRange12512))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange12544 signRange12576) (Sweep.Checked.join signRange12608 signRange12640)) (Sweep.Checked.join (Sweep.Checked.join signRange12672 signRange12704) (Sweep.Checked.join signRange12736 signRange12768)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange12800 signRange12832) (Sweep.Checked.join signRange12864 signRange12896)) (Sweep.Checked.join (Sweep.Checked.join signRange12928 signRange12960) (Sweep.Checked.join signRange12992 signRange13024))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange13056 signRange13088) (Sweep.Checked.join signRange13120 signRange13152)) (Sweep.Checked.join (Sweep.Checked.join signRange13184 signRange13216) (Sweep.Checked.join signRange13248 signRange13280)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
