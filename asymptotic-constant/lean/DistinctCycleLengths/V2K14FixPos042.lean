module
public import DistinctCycleLengths.V2K14FixRaw
public import DistinctCycleLengths.V2K14FixedPieceTest

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem signRange43008 : Checked (pieceOK sweep) 43008 43040 :=
  checked_range _ 43008 32 (by decide +kernel)
private theorem signRange43040 : Checked (pieceOK sweep) 43040 43072 :=
  checked_range _ 43040 32 (by decide +kernel)
private theorem signRange43072 : Checked (pieceOK sweep) 43072 43104 :=
  checked_range _ 43072 32 (by decide +kernel)
private theorem signRange43104 : Checked (pieceOK sweep) 43104 43136 :=
  checked_range _ 43104 32 (by decide +kernel)
private theorem signRange43136 : Checked (pieceOK sweep) 43136 43168 :=
  checked_range _ 43136 32 (by decide +kernel)
private theorem signRange43168 : Checked (pieceOK sweep) 43168 43200 :=
  checked_range _ 43168 32 (by decide +kernel)
private theorem signRange43200 : Checked (pieceOK sweep) 43200 43232 :=
  checked_range _ 43200 32 (by decide +kernel)
private theorem signRange43232 : Checked (pieceOK sweep) 43232 43264 :=
  checked_range _ 43232 32 (by decide +kernel)
private theorem signRange43264 : Checked (pieceOK sweep) 43264 43296 :=
  checked_range _ 43264 32 (by decide +kernel)
private theorem signRange43296 : Checked (pieceOK sweep) 43296 43328 :=
  checked_range _ 43296 32 (by decide +kernel)
private theorem signRange43328 : Checked (pieceOK sweep) 43328 43360 :=
  checked_range _ 43328 32 (by decide +kernel)
private theorem signRange43360 : Checked (pieceOK sweep) 43360 43392 :=
  checked_range _ 43360 32 (by decide +kernel)
private theorem signRange43392 : Checked (pieceOK sweep) 43392 43424 :=
  checked_range _ 43392 32 (by decide +kernel)
private theorem signRange43424 : Checked (pieceOK sweep) 43424 43456 :=
  checked_range _ 43424 32 (by decide +kernel)
private theorem signRange43456 : Checked (pieceOK sweep) 43456 43488 :=
  checked_range _ 43456 32 (by decide +kernel)
private theorem signRange43488 : Checked (pieceOK sweep) 43488 43520 :=
  checked_range _ 43488 32 (by decide +kernel)
private theorem signRange43520 : Checked (pieceOK sweep) 43520 43552 :=
  checked_range _ 43520 32 (by decide +kernel)
private theorem signRange43552 : Checked (pieceOK sweep) 43552 43584 :=
  checked_range _ 43552 32 (by decide +kernel)
private theorem signRange43584 : Checked (pieceOK sweep) 43584 43616 :=
  checked_range _ 43584 32 (by decide +kernel)
private theorem signRange43616 : Checked (pieceOK sweep) 43616 43648 :=
  checked_range _ 43616 32 (by decide +kernel)
private theorem signRange43648 : Checked (pieceOK sweep) 43648 43680 :=
  checked_range _ 43648 32 (by decide +kernel)
private theorem signRange43680 : Checked (pieceOK sweep) 43680 43712 :=
  checked_range _ 43680 32 (by decide +kernel)
private theorem signRange43712 : Checked (pieceOK sweep) 43712 43744 :=
  checked_range _ 43712 32 (by decide +kernel)
private theorem signRange43744 : Checked (pieceOK sweep) 43744 43776 :=
  checked_range _ 43744 32 (by decide +kernel)
private theorem signRange43776 : Checked (pieceOK sweep) 43776 43808 :=
  checked_range _ 43776 32 (by decide +kernel)
private theorem signRange43808 : Checked (pieceOK sweep) 43808 43840 :=
  checked_range _ 43808 32 (by decide +kernel)
private theorem signRange43840 : Checked (pieceOK sweep) 43840 43872 :=
  checked_range _ 43840 32 (by decide +kernel)
private theorem signRange43872 : Checked (pieceOK sweep) 43872 43904 :=
  checked_range _ 43872 32 (by decide +kernel)
private theorem signRange43904 : Checked (pieceOK sweep) 43904 43936 :=
  checked_range _ 43904 32 (by decide +kernel)
private theorem signRange43936 : Checked (pieceOK sweep) 43936 43968 :=
  checked_range _ 43936 32 (by decide +kernel)
private theorem signRange43968 : Checked (pieceOK sweep) 43968 44000 :=
  checked_range _ 43968 32 (by decide +kernel)
private theorem signRange44000 : Checked (pieceOK sweep) 44000 44032 :=
  checked_range _ 44000 32 (by decide +kernel)
theorem signBlock42 : Checked (pieceOK sweep) 43008 44032 :=
  (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange43008 signRange43040) (Sweep.Checked.join signRange43072 signRange43104)) (Sweep.Checked.join (Sweep.Checked.join signRange43136 signRange43168) (Sweep.Checked.join signRange43200 signRange43232))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange43264 signRange43296) (Sweep.Checked.join signRange43328 signRange43360)) (Sweep.Checked.join (Sweep.Checked.join signRange43392 signRange43424) (Sweep.Checked.join signRange43456 signRange43488)))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange43520 signRange43552) (Sweep.Checked.join signRange43584 signRange43616)) (Sweep.Checked.join (Sweep.Checked.join signRange43648 signRange43680) (Sweep.Checked.join signRange43712 signRange43744))) (Sweep.Checked.join (Sweep.Checked.join (Sweep.Checked.join signRange43776 signRange43808) (Sweep.Checked.join signRange43840 signRange43872)) (Sweep.Checked.join (Sweep.Checked.join signRange43904 signRange43936) (Sweep.Checked.join signRange43968 signRange44000)))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
