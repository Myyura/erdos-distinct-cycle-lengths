module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange91136 : Checked (pieceOK sweep) 91136 91168 :=
  checked_range _ 91136 32 (by decide +kernel)
private theorem signRange91168 : Checked (pieceOK sweep) 91168 91200 :=
  checked_range _ 91168 32 (by decide +kernel)
private theorem signRange91200 : Checked (pieceOK sweep) 91200 91232 :=
  checked_range _ 91200 32 (by decide +kernel)
private theorem signRange91232 : Checked (pieceOK sweep) 91232 91264 :=
  checked_range _ 91232 32 (by decide +kernel)
private theorem signRange91264 : Checked (pieceOK sweep) 91264 91296 :=
  checked_range _ 91264 32 (by decide +kernel)
private theorem signRange91296 : Checked (pieceOK sweep) 91296 91328 :=
  checked_range _ 91296 32 (by decide +kernel)
private theorem signRange91328 : Checked (pieceOK sweep) 91328 91360 :=
  checked_range _ 91328 32 (by decide +kernel)
private theorem signRange91360 : Checked (pieceOK sweep) 91360 91392 :=
  checked_range _ 91360 32 (by decide +kernel)
private theorem signRange91392 : Checked (pieceOK sweep) 91392 91424 :=
  checked_range _ 91392 32 (by decide +kernel)
private theorem signRange91424 : Checked (pieceOK sweep) 91424 91456 :=
  checked_range _ 91424 32 (by decide +kernel)
private theorem signRange91456 : Checked (pieceOK sweep) 91456 91488 :=
  checked_range _ 91456 32 (by decide +kernel)
private theorem signRange91488 : Checked (pieceOK sweep) 91488 91520 :=
  checked_range _ 91488 32 (by decide +kernel)
private theorem signRange91520 : Checked (pieceOK sweep) 91520 91552 :=
  checked_range _ 91520 32 (by decide +kernel)
private theorem signRange91552 : Checked (pieceOK sweep) 91552 91584 :=
  checked_range _ 91552 32 (by decide +kernel)
private theorem signRange91584 : Checked (pieceOK sweep) 91584 91616 :=
  checked_range _ 91584 32 (by decide +kernel)
private theorem signRange91616 : Checked (pieceOK sweep) 91616 91648 :=
  checked_range _ 91616 32 (by decide +kernel)
private theorem signRange91648 : Checked (pieceOK sweep) 91648 91680 :=
  checked_range _ 91648 32 (by decide +kernel)
private theorem signRange91680 : Checked (pieceOK sweep) 91680 91712 :=
  checked_range _ 91680 32 (by decide +kernel)
private theorem signRange91712 : Checked (pieceOK sweep) 91712 91744 :=
  checked_range _ 91712 32 (by decide +kernel)
private theorem signRange91744 : Checked (pieceOK sweep) 91744 91776 :=
  checked_range _ 91744 32 (by decide +kernel)
private theorem signRange91776 : Checked (pieceOK sweep) 91776 91808 :=
  checked_range _ 91776 32 (by decide +kernel)
private theorem signRange91808 : Checked (pieceOK sweep) 91808 91840 :=
  checked_range _ 91808 32 (by decide +kernel)
private theorem signRange91840 : Checked (pieceOK sweep) 91840 91872 :=
  checked_range _ 91840 32 (by decide +kernel)
private theorem signRange91872 : Checked (pieceOK sweep) 91872 91904 :=
  checked_range _ 91872 32 (by decide +kernel)
private theorem signRange91904 : Checked (pieceOK sweep) 91904 91936 :=
  checked_range _ 91904 32 (by decide +kernel)
private theorem signRange91936 : Checked (pieceOK sweep) 91936 91968 :=
  checked_range _ 91936 32 (by decide +kernel)
private theorem signRange91968 : Checked (pieceOK sweep) 91968 92000 :=
  checked_range _ 91968 32 (by decide +kernel)
private theorem signRange92000 : Checked (pieceOK sweep) 92000 92032 :=
  checked_range _ 92000 32 (by decide +kernel)
private theorem signRange92032 : Checked (pieceOK sweep) 92032 92064 :=
  checked_range _ 92032 32 (by decide +kernel)
private theorem signRange92064 : Checked (pieceOK sweep) 92064 92096 :=
  checked_range _ 92064 32 (by decide +kernel)
private theorem signRange92096 : Checked (pieceOK sweep) 92096 92128 :=
  checked_range _ 92096 32 (by decide +kernel)
private theorem signRange92128 : Checked (pieceOK sweep) 92128 92160 :=
  checked_range _ 92128 32 (by decide +kernel)
theorem signBlock89 : Checked (pieceOK sweep) 91136 92160 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange91136 signRange91168) (Sweep.Checked.join signRange91200 signRange91232)) (Sweep.Checked.join (Sweep.Checked.join signRange91264 signRange91296) (Sweep.Checked.join signRange91328 signRange91360))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange91392 signRange91424) (Sweep.Checked.join signRange91456 signRange91488)) (Sweep.Checked.join (Sweep.Checked.join signRange91520 signRange91552) (Sweep.Checked.join signRange91584 signRange91616)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange91648 signRange91680) (Sweep.Checked.join signRange91712 signRange91744)) (Sweep.Checked.join (Sweep.Checked.join signRange91776 signRange91808) (Sweep.Checked.join signRange91840 signRange91872))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange91904 signRange91936) (Sweep.Checked.join signRange91968 signRange92000)) (Sweep.Checked.join (Sweep.Checked.join signRange92032 signRange92064) (Sweep.Checked.join signRange92096 signRange92128)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
