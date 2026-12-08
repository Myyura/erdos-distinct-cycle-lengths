module
public import DistinctCycleLengths.V2K14MovingOccupation
public import DistinctCycleLengths.CurrentPhysicalCells
public import DistinctCycleLengths.V2K14MovingDigits00
public import DistinctCycleLengths.V2K14MovingDigits01
public import DistinctCycleLengths.V2K14MovingDigits02
public import DistinctCycleLengths.V2K14MovingDigits03
public import DistinctCycleLengths.V2K14MovingDigits04
public import DistinctCycleLengths.V2K14MovingDigits05
public import DistinctCycleLengths.V2K14MovingDigits06
public import DistinctCycleLengths.V2K14MovingDigits07
public import DistinctCycleLengths.V2K14MovingDigits08
public import DistinctCycleLengths.V2K14MovingDigits09
public import DistinctCycleLengths.V2K14MovingDigits10

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 12000

theorem digitsChecked : scanDigits occupation 0 cells = some (0,0) := by
  unfold cells
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits60
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits59
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits58
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits57
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits56
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits55
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits54
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits53
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits52
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits51
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits50
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits49
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits48
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits47
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits46
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits45
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits44
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits43
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits42
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits41
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits40
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits39
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits38
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits37
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits36
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits35
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits34
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits33
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits32
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits31
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits30
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits29
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits28
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits27
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits26
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits25
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits24
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits23
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits22
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits21
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits20
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits19
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits18
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits17
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits16
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits15
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits14
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits13
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits12
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits11
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits10
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits09
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits08
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits07
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits06
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits05
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits04
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits03
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits02
  apply digitScan_append _ _ _ _ _ _ _ _ _ digits01
  exact digits00

private theorem scan_reads {w v : Nat} {x y : Int} {cs : List (Int × Int)}
    (h : scanDigits w x cs = some (v,y)) {i : Nat} (hi : i < cs.length) :
    (layerEntries x cs i).2 = (digit w i : Int) := by
  induction cs generalizing w x i with
  | nil => simp at hi
  | cons p cs ih =>
    obtain ⟨d,c⟩ := p
    simp only [scanDigits] at h
    split at h <;> rename_i eqn
    · cases i with
      | zero => simpa [layerEntries,digit] using eqn
      | succ i =>
        have mem : i < cs.length := by simpa using hi
        change (layerEntries (x+d) cs i).2 = _
        rw [ih h mem]
        simp only [digit,Nat.div_div_eq_div_mul,pow_succ']
    · contradiction

theorem registered_digit (i : CellIndex) :
    (digit occupation i.val : Int) = (layerEntries 0 cells i.val).2 := by
  have mem : i.val < cells.length := by rw [cell_count]; exact i.isLt
  exact (scan_reads digitsChecked mem).symm

theorem registered_load (i : CellIndex) :
    (blockLoad nativeRows i.val : Int) = (layerEntries 0 cells i.val).2 := by
  have mem : i.val < cells.length := by rw [cell_count]; exact i.isLt
  rw [← occupation_digit _ i.isLt,scan_reads digitsChecked mem]

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
