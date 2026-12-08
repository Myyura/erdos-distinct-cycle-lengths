module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange2048 : Checked (pieceOK sweep) 2048 2080 :=
  checked_range _ 2048 32 (by decide +kernel)
private theorem signRange2080 : Checked (pieceOK sweep) 2080 2112 :=
  checked_range _ 2080 32 (by decide +kernel)
private theorem signRange2112 : Checked (pieceOK sweep) 2112 2144 :=
  checked_range _ 2112 32 (by decide +kernel)
private theorem signRange2144 : Checked (pieceOK sweep) 2144 2176 :=
  checked_range _ 2144 32 (by decide +kernel)
private theorem signRange2176 : Checked (pieceOK sweep) 2176 2208 :=
  checked_range _ 2176 32 (by decide +kernel)
private theorem signRange2208 : Checked (pieceOK sweep) 2208 2240 :=
  checked_range _ 2208 32 (by decide +kernel)
private theorem signRange2240 : Checked (pieceOK sweep) 2240 2272 :=
  checked_range _ 2240 32 (by decide +kernel)
private theorem signRange2272 : Checked (pieceOK sweep) 2272 2304 :=
  checked_range _ 2272 32 (by decide +kernel)
private theorem signRange2304 : Checked (pieceOK sweep) 2304 2336 :=
  checked_range _ 2304 32 (by decide +kernel)
private theorem signRange2336 : Checked (pieceOK sweep) 2336 2368 :=
  checked_range _ 2336 32 (by decide +kernel)
private theorem signRange2368 : Checked (pieceOK sweep) 2368 2400 :=
  checked_range _ 2368 32 (by decide +kernel)
private theorem signRange2400 : Checked (pieceOK sweep) 2400 2432 :=
  checked_range _ 2400 32 (by decide +kernel)
private theorem signRange2432 : Checked (pieceOK sweep) 2432 2464 :=
  checked_range _ 2432 32 (by decide +kernel)
private theorem signRange2464 : Checked (pieceOK sweep) 2464 2496 :=
  checked_range _ 2464 32 (by decide +kernel)
private theorem signRange2496 : Checked (pieceOK sweep) 2496 2528 :=
  checked_range _ 2496 32 (by decide +kernel)
private theorem signRange2528 : Checked (pieceOK sweep) 2528 2560 :=
  checked_range _ 2528 32 (by decide +kernel)
private theorem signRange2560 : Checked (pieceOK sweep) 2560 2592 :=
  checked_range _ 2560 32 (by decide +kernel)
private theorem signRange2592 : Checked (pieceOK sweep) 2592 2624 :=
  checked_range _ 2592 32 (by decide +kernel)
private theorem signRange2624 : Checked (pieceOK sweep) 2624 2656 :=
  checked_range _ 2624 32 (by decide +kernel)
private theorem signRange2656 : Checked (pieceOK sweep) 2656 2688 :=
  checked_range _ 2656 32 (by decide +kernel)
private theorem signRange2688 : Checked (pieceOK sweep) 2688 2720 :=
  checked_range _ 2688 32 (by decide +kernel)
private theorem signRange2720 : Checked (pieceOK sweep) 2720 2752 :=
  checked_range _ 2720 32 (by decide +kernel)
private theorem signRange2752 : Checked (pieceOK sweep) 2752 2784 :=
  checked_range _ 2752 32 (by decide +kernel)
private theorem signRange2784 : Checked (pieceOK sweep) 2784 2816 :=
  checked_range _ 2784 32 (by decide +kernel)
private theorem signRange2816 : Checked (pieceOK sweep) 2816 2848 :=
  checked_range _ 2816 32 (by decide +kernel)
private theorem signRange2848 : Checked (pieceOK sweep) 2848 2880 :=
  checked_range _ 2848 32 (by decide +kernel)
private theorem signRange2880 : Checked (pieceOK sweep) 2880 2912 :=
  checked_range _ 2880 32 (by decide +kernel)
private theorem signRange2912 : Checked (pieceOK sweep) 2912 2944 :=
  checked_range _ 2912 32 (by decide +kernel)
private theorem signRange2944 : Checked (pieceOK sweep) 2944 2976 :=
  checked_range _ 2944 32 (by decide +kernel)
private theorem signRange2976 : Checked (pieceOK sweep) 2976 3008 :=
  checked_range _ 2976 32 (by decide +kernel)
private theorem signRange3008 : Checked (pieceOK sweep) 3008 3040 :=
  checked_range _ 3008 32 (by decide +kernel)
private theorem signRange3040 : Checked (pieceOK sweep) 3040 3072 :=
  checked_range _ 3040 32 (by decide +kernel)
theorem signBlock2 : Checked (pieceOK sweep) 2048 3072 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange2048 signRange2080) (Sweep.Checked.join signRange2112 signRange2144)) (Sweep.Checked.join (Sweep.Checked.join signRange2176 signRange2208) (Sweep.Checked.join signRange2240 signRange2272))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange2304 signRange2336) (Sweep.Checked.join signRange2368 signRange2400)) (Sweep.Checked.join (Sweep.Checked.join signRange2432 signRange2464) (Sweep.Checked.join signRange2496 signRange2528)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange2560 signRange2592) (Sweep.Checked.join signRange2624 signRange2656)) (Sweep.Checked.join (Sweep.Checked.join signRange2688 signRange2720) (Sweep.Checked.join signRange2752 signRange2784))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange2816 signRange2848) (Sweep.Checked.join signRange2880 signRange2912)) (Sweep.Checked.join (Sweep.Checked.join signRange2944 signRange2976) (Sweep.Checked.join signRange3008 signRange3040)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
