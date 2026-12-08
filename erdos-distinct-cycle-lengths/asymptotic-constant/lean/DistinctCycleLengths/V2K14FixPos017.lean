module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange17408 : Checked (pieceOK sweep) 17408 17440 :=
  checked_range _ 17408 32 (by decide +kernel)
private theorem signRange17440 : Checked (pieceOK sweep) 17440 17472 :=
  checked_range _ 17440 32 (by decide +kernel)
private theorem signRange17472 : Checked (pieceOK sweep) 17472 17504 :=
  checked_range _ 17472 32 (by decide +kernel)
private theorem signRange17504 : Checked (pieceOK sweep) 17504 17536 :=
  checked_range _ 17504 32 (by decide +kernel)
private theorem signRange17536 : Checked (pieceOK sweep) 17536 17568 :=
  checked_range _ 17536 32 (by decide +kernel)
private theorem signRange17568 : Checked (pieceOK sweep) 17568 17600 :=
  checked_range _ 17568 32 (by decide +kernel)
private theorem signRange17600 : Checked (pieceOK sweep) 17600 17632 :=
  checked_range _ 17600 32 (by decide +kernel)
private theorem signRange17632 : Checked (pieceOK sweep) 17632 17664 :=
  checked_range _ 17632 32 (by decide +kernel)
private theorem signRange17664 : Checked (pieceOK sweep) 17664 17696 :=
  checked_range _ 17664 32 (by decide +kernel)
private theorem signRange17696 : Checked (pieceOK sweep) 17696 17728 :=
  checked_range _ 17696 32 (by decide +kernel)
private theorem signRange17728 : Checked (pieceOK sweep) 17728 17760 :=
  checked_range _ 17728 32 (by decide +kernel)
private theorem signRange17760 : Checked (pieceOK sweep) 17760 17792 :=
  checked_range _ 17760 32 (by decide +kernel)
private theorem signRange17792 : Checked (pieceOK sweep) 17792 17824 :=
  checked_range _ 17792 32 (by decide +kernel)
private theorem signRange17824 : Checked (pieceOK sweep) 17824 17856 :=
  checked_range _ 17824 32 (by decide +kernel)
private theorem signRange17856 : Checked (pieceOK sweep) 17856 17888 :=
  checked_range _ 17856 32 (by decide +kernel)
private theorem signRange17888 : Checked (pieceOK sweep) 17888 17920 :=
  checked_range _ 17888 32 (by decide +kernel)
private theorem signRange17920 : Checked (pieceOK sweep) 17920 17952 :=
  checked_range _ 17920 32 (by decide +kernel)
private theorem signRange17952 : Checked (pieceOK sweep) 17952 17984 :=
  checked_range _ 17952 32 (by decide +kernel)
private theorem signRange17984 : Checked (pieceOK sweep) 17984 18016 :=
  checked_range _ 17984 32 (by decide +kernel)
private theorem signRange18016 : Checked (pieceOK sweep) 18016 18048 :=
  checked_range _ 18016 32 (by decide +kernel)
private theorem signRange18048 : Checked (pieceOK sweep) 18048 18080 :=
  checked_range _ 18048 32 (by decide +kernel)
private theorem signRange18080 : Checked (pieceOK sweep) 18080 18112 :=
  checked_range _ 18080 32 (by decide +kernel)
private theorem signRange18112 : Checked (pieceOK sweep) 18112 18144 :=
  checked_range _ 18112 32 (by decide +kernel)
private theorem signRange18144 : Checked (pieceOK sweep) 18144 18176 :=
  checked_range _ 18144 32 (by decide +kernel)
private theorem signRange18176 : Checked (pieceOK sweep) 18176 18208 :=
  checked_range _ 18176 32 (by decide +kernel)
private theorem signRange18208 : Checked (pieceOK sweep) 18208 18240 :=
  checked_range _ 18208 32 (by decide +kernel)
private theorem signRange18240 : Checked (pieceOK sweep) 18240 18272 :=
  checked_range _ 18240 32 (by decide +kernel)
private theorem signRange18272 : Checked (pieceOK sweep) 18272 18304 :=
  checked_range _ 18272 32 (by decide +kernel)
private theorem signRange18304 : Checked (pieceOK sweep) 18304 18336 :=
  checked_range _ 18304 32 (by decide +kernel)
private theorem signRange18336 : Checked (pieceOK sweep) 18336 18368 :=
  checked_range _ 18336 32 (by decide +kernel)
private theorem signRange18368 : Checked (pieceOK sweep) 18368 18400 :=
  checked_range _ 18368 32 (by decide +kernel)
private theorem signRange18400 : Checked (pieceOK sweep) 18400 18432 :=
  checked_range _ 18400 32 (by decide +kernel)
theorem signBlock17 : Checked (pieceOK sweep) 17408 18432 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange17408 signRange17440) (Sweep.Checked.join signRange17472 signRange17504)) (Sweep.Checked.join (Sweep.Checked.join signRange17536 signRange17568) (Sweep.Checked.join signRange17600 signRange17632))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange17664 signRange17696) (Sweep.Checked.join signRange17728 signRange17760)) (Sweep.Checked.join (Sweep.Checked.join signRange17792 signRange17824) (Sweep.Checked.join signRange17856 signRange17888)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange17920 signRange17952) (Sweep.Checked.join signRange17984 signRange18016)) (Sweep.Checked.join (Sweep.Checked.join signRange18048 signRange18080) (Sweep.Checked.join signRange18112 signRange18144))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange18176 signRange18208) (Sweep.Checked.join signRange18240 signRange18272)) (Sweep.Checked.join (Sweep.Checked.join signRange18304 signRange18336) (Sweep.Checked.join signRange18368 signRange18400)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
