module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange35840 : Checked (pieceOK sweep) 35840 35872 :=
  checked_range _ 35840 32 (by decide +kernel)
private theorem signRange35872 : Checked (pieceOK sweep) 35872 35904 :=
  checked_range _ 35872 32 (by decide +kernel)
private theorem signRange35904 : Checked (pieceOK sweep) 35904 35936 :=
  checked_range _ 35904 32 (by decide +kernel)
private theorem signRange35936 : Checked (pieceOK sweep) 35936 35968 :=
  checked_range _ 35936 32 (by decide +kernel)
private theorem signRange35968 : Checked (pieceOK sweep) 35968 36000 :=
  checked_range _ 35968 32 (by decide +kernel)
private theorem signRange36000 : Checked (pieceOK sweep) 36000 36032 :=
  checked_range _ 36000 32 (by decide +kernel)
private theorem signRange36032 : Checked (pieceOK sweep) 36032 36064 :=
  checked_range _ 36032 32 (by decide +kernel)
private theorem signRange36064 : Checked (pieceOK sweep) 36064 36096 :=
  checked_range _ 36064 32 (by decide +kernel)
private theorem signRange36096 : Checked (pieceOK sweep) 36096 36128 :=
  checked_range _ 36096 32 (by decide +kernel)
private theorem signRange36128 : Checked (pieceOK sweep) 36128 36160 :=
  checked_range _ 36128 32 (by decide +kernel)
private theorem signRange36160 : Checked (pieceOK sweep) 36160 36192 :=
  checked_range _ 36160 32 (by decide +kernel)
private theorem signRange36192 : Checked (pieceOK sweep) 36192 36224 :=
  checked_range _ 36192 32 (by decide +kernel)
private theorem signRange36224 : Checked (pieceOK sweep) 36224 36256 :=
  checked_range _ 36224 32 (by decide +kernel)
private theorem signRange36256 : Checked (pieceOK sweep) 36256 36288 :=
  checked_range _ 36256 32 (by decide +kernel)
private theorem signRange36288 : Checked (pieceOK sweep) 36288 36320 :=
  checked_range _ 36288 32 (by decide +kernel)
private theorem signRange36320 : Checked (pieceOK sweep) 36320 36352 :=
  checked_range _ 36320 32 (by decide +kernel)
private theorem signRange36352 : Checked (pieceOK sweep) 36352 36384 :=
  checked_range _ 36352 32 (by decide +kernel)
private theorem signRange36384 : Checked (pieceOK sweep) 36384 36416 :=
  checked_range _ 36384 32 (by decide +kernel)
private theorem signRange36416 : Checked (pieceOK sweep) 36416 36448 :=
  checked_range _ 36416 32 (by decide +kernel)
private theorem signRange36448 : Checked (pieceOK sweep) 36448 36480 :=
  checked_range _ 36448 32 (by decide +kernel)
private theorem signRange36480 : Checked (pieceOK sweep) 36480 36512 :=
  checked_range _ 36480 32 (by decide +kernel)
private theorem signRange36512 : Checked (pieceOK sweep) 36512 36544 :=
  checked_range _ 36512 32 (by decide +kernel)
private theorem signRange36544 : Checked (pieceOK sweep) 36544 36576 :=
  checked_range _ 36544 32 (by decide +kernel)
private theorem signRange36576 : Checked (pieceOK sweep) 36576 36608 :=
  checked_range _ 36576 32 (by decide +kernel)
private theorem signRange36608 : Checked (pieceOK sweep) 36608 36640 :=
  checked_range _ 36608 32 (by decide +kernel)
private theorem signRange36640 : Checked (pieceOK sweep) 36640 36672 :=
  checked_range _ 36640 32 (by decide +kernel)
private theorem signRange36672 : Checked (pieceOK sweep) 36672 36704 :=
  checked_range _ 36672 32 (by decide +kernel)
private theorem signRange36704 : Checked (pieceOK sweep) 36704 36736 :=
  checked_range _ 36704 32 (by decide +kernel)
private theorem signRange36736 : Checked (pieceOK sweep) 36736 36768 :=
  checked_range _ 36736 32 (by decide +kernel)
private theorem signRange36768 : Checked (pieceOK sweep) 36768 36800 :=
  checked_range _ 36768 32 (by decide +kernel)
private theorem signRange36800 : Checked (pieceOK sweep) 36800 36832 :=
  checked_range _ 36800 32 (by decide +kernel)
private theorem signRange36832 : Checked (pieceOK sweep) 36832 36864 :=
  checked_range _ 36832 32 (by decide +kernel)
theorem signBlock35 : Checked (pieceOK sweep) 35840 36864 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange35840 signRange35872) (Sweep.Checked.join signRange35904 signRange35936)) (Sweep.Checked.join (Sweep.Checked.join signRange35968 signRange36000) (Sweep.Checked.join signRange36032 signRange36064))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange36096 signRange36128) (Sweep.Checked.join signRange36160 signRange36192)) (Sweep.Checked.join (Sweep.Checked.join signRange36224 signRange36256) (Sweep.Checked.join signRange36288 signRange36320)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange36352 signRange36384) (Sweep.Checked.join signRange36416 signRange36448)) (Sweep.Checked.join (Sweep.Checked.join signRange36480 signRange36512) (Sweep.Checked.join signRange36544 signRange36576))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange36608 signRange36640) (Sweep.Checked.join signRange36672 signRange36704)) (Sweep.Checked.join (Sweep.Checked.join signRange36736 signRange36768) (Sweep.Checked.join signRange36800 signRange36832)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
