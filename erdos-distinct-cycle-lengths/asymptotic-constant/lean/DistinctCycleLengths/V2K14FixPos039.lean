module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange39936 : Checked (pieceOK sweep) 39936 39968 :=
  checked_range _ 39936 32 (by decide +kernel)
private theorem signRange39968 : Checked (pieceOK sweep) 39968 40000 :=
  checked_range _ 39968 32 (by decide +kernel)
private theorem signRange40000 : Checked (pieceOK sweep) 40000 40032 :=
  checked_range _ 40000 32 (by decide +kernel)
private theorem signRange40032 : Checked (pieceOK sweep) 40032 40064 :=
  checked_range _ 40032 32 (by decide +kernel)
private theorem signRange40064 : Checked (pieceOK sweep) 40064 40096 :=
  checked_range _ 40064 32 (by decide +kernel)
private theorem signRange40096 : Checked (pieceOK sweep) 40096 40128 :=
  checked_range _ 40096 32 (by decide +kernel)
private theorem signRange40128 : Checked (pieceOK sweep) 40128 40160 :=
  checked_range _ 40128 32 (by decide +kernel)
private theorem signRange40160 : Checked (pieceOK sweep) 40160 40192 :=
  checked_range _ 40160 32 (by decide +kernel)
private theorem signRange40192 : Checked (pieceOK sweep) 40192 40224 :=
  checked_range _ 40192 32 (by decide +kernel)
private theorem signRange40224 : Checked (pieceOK sweep) 40224 40256 :=
  checked_range _ 40224 32 (by decide +kernel)
private theorem signRange40256 : Checked (pieceOK sweep) 40256 40288 :=
  checked_range _ 40256 32 (by decide +kernel)
private theorem signRange40288 : Checked (pieceOK sweep) 40288 40320 :=
  checked_range _ 40288 32 (by decide +kernel)
private theorem signRange40320 : Checked (pieceOK sweep) 40320 40352 :=
  checked_range _ 40320 32 (by decide +kernel)
private theorem signRange40352 : Checked (pieceOK sweep) 40352 40384 :=
  checked_range _ 40352 32 (by decide +kernel)
private theorem signRange40384 : Checked (pieceOK sweep) 40384 40416 :=
  checked_range _ 40384 32 (by decide +kernel)
private theorem signRange40416 : Checked (pieceOK sweep) 40416 40448 :=
  checked_range _ 40416 32 (by decide +kernel)
private theorem signRange40448 : Checked (pieceOK sweep) 40448 40480 :=
  checked_range _ 40448 32 (by decide +kernel)
private theorem signRange40480 : Checked (pieceOK sweep) 40480 40512 :=
  checked_range _ 40480 32 (by decide +kernel)
private theorem signRange40512 : Checked (pieceOK sweep) 40512 40544 :=
  checked_range _ 40512 32 (by decide +kernel)
private theorem signRange40544 : Checked (pieceOK sweep) 40544 40576 :=
  checked_range _ 40544 32 (by decide +kernel)
private theorem signRange40576 : Checked (pieceOK sweep) 40576 40608 :=
  checked_range _ 40576 32 (by decide +kernel)
private theorem signRange40608 : Checked (pieceOK sweep) 40608 40640 :=
  checked_range _ 40608 32 (by decide +kernel)
private theorem signRange40640 : Checked (pieceOK sweep) 40640 40672 :=
  checked_range _ 40640 32 (by decide +kernel)
private theorem signRange40672 : Checked (pieceOK sweep) 40672 40704 :=
  checked_range _ 40672 32 (by decide +kernel)
private theorem signRange40704 : Checked (pieceOK sweep) 40704 40736 :=
  checked_range _ 40704 32 (by decide +kernel)
private theorem signRange40736 : Checked (pieceOK sweep) 40736 40768 :=
  checked_range _ 40736 32 (by decide +kernel)
private theorem signRange40768 : Checked (pieceOK sweep) 40768 40800 :=
  checked_range _ 40768 32 (by decide +kernel)
private theorem signRange40800 : Checked (pieceOK sweep) 40800 40832 :=
  checked_range _ 40800 32 (by decide +kernel)
private theorem signRange40832 : Checked (pieceOK sweep) 40832 40864 :=
  checked_range _ 40832 32 (by decide +kernel)
private theorem signRange40864 : Checked (pieceOK sweep) 40864 40896 :=
  checked_range _ 40864 32 (by decide +kernel)
private theorem signRange40896 : Checked (pieceOK sweep) 40896 40928 :=
  checked_range _ 40896 32 (by decide +kernel)
private theorem signRange40928 : Checked (pieceOK sweep) 40928 40960 :=
  checked_range _ 40928 32 (by decide +kernel)
theorem signBlock39 : Checked (pieceOK sweep) 39936 40960 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange39936 signRange39968) (Sweep.Checked.join signRange40000 signRange40032)) (Sweep.Checked.join (Sweep.Checked.join signRange40064 signRange40096) (Sweep.Checked.join signRange40128 signRange40160))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange40192 signRange40224) (Sweep.Checked.join signRange40256 signRange40288)) (Sweep.Checked.join (Sweep.Checked.join signRange40320 signRange40352) (Sweep.Checked.join signRange40384 signRange40416)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange40448 signRange40480) (Sweep.Checked.join signRange40512 signRange40544)) (Sweep.Checked.join (Sweep.Checked.join signRange40576 signRange40608) (Sweep.Checked.join signRange40640 signRange40672))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange40704 signRange40736) (Sweep.Checked.join signRange40768 signRange40800)) (Sweep.Checked.join (Sweep.Checked.join signRange40832 signRange40864) (Sweep.Checked.join signRange40896 signRange40928)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
