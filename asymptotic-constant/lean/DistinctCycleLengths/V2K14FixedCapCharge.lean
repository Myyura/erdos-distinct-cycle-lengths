module
public import DistinctCycleLengths.V2K14FixedRegister
public import DistinctCycleLengths.V2K14FixCapRegister00
public import DistinctCycleLengths.V2K14FixCapRegister01
public import DistinctCycleLengths.V2K14FixCapRegister02
public import DistinctCycleLengths.V2K14FixCapRegister03
public import DistinctCycleLengths.V2K14FixCapRegister04
public import DistinctCycleLengths.V2K14FixCapRegister05
public import DistinctCycleLengths.V2K14FixCapRegister06
public import DistinctCycleLengths.V2K14FixCapRegister07
public import DistinctCycleLengths.V2K14FixCapRegister08
public import DistinctCycleLengths.V2K14FixCapRegister09
public import DistinctCycleLengths.V2K14FixCapRegister10
public import DistinctCycleLengths.V2K14FixCapRegister11
public import DistinctCycleLengths.V2K14FixCapRegister12
public import DistinctCycleLengths.V2K14FixCapRegister13
public import DistinctCycleLengths.V2K14FixCapRegister14
public import DistinctCycleLengths.V2K14FixCapRegister15
public import DistinctCycleLengths.V2K14FixCapRegister16
public import DistinctCycleLengths.V2K14FixCapRegister17
public import DistinctCycleLengths.V2K14FixCapRegister18
public import DistinctCycleLengths.V2K14FixCapRegister19
public import DistinctCycleLengths.V2K14FixCapRegister20
public import DistinctCycleLengths.V2K14FixCapRegister21
public import DistinctCycleLengths.V2K14FixCapRegister22
public import DistinctCycleLengths.V2K14FixCapRegister23
public import DistinctCycleLengths.V2K14FixCapRegister24
public import DistinctCycleLengths.V2K14FixCapRegister25
public import DistinctCycleLengths.V2K14FixCapRegister26
public import DistinctCycleLengths.V2K14FixCapRegister27
public import DistinctCycleLengths.V2K14FixCapRegister28
public import DistinctCycleLengths.V2K14FixCapRegister29
public import DistinctCycleLengths.V2K14FixCapRegister30
public import DistinctCycleLengths.V2K14FixCapRegister31
public import DistinctCycleLengths.V2K14FixCapRegister32
public import DistinctCycleLengths.V2K14FixCapRegister33
public import DistinctCycleLengths.V2K14FixCapRegister34
public import DistinctCycleLengths.V2K14FixCapRegister35
public import DistinctCycleLengths.V2K14FixCapRegister36
public import DistinctCycleLengths.V2K14FixCapRegister37
public import DistinctCycleLengths.V2K14FixCapRegister38
public import DistinctCycleLengths.V2K14FixCapRegister39
public import DistinctCycleLengths.V2K14FixCapRegister40
public import DistinctCycleLengths.V2K14FixCapRegister41
public import DistinctCycleLengths.V2K14FixCapRegister42
public import DistinctCycleLengths.V2K14FixCapRegister43
public import DistinctCycleLengths.V2K14FixCapRegister44
public import DistinctCycleLengths.V2K14FixCapRegister45
public import DistinctCycleLengths.V2K14FixCapRegister46
public import DistinctCycleLengths.V2K14FixCapRegister47
public import DistinctCycleLengths.V2K14FixCapRegister48
public import DistinctCycleLengths.V2K14FixCapRegister49
public import DistinctCycleLengths.V2K14FixCapRegister50
public import DistinctCycleLengths.V2K14FixCapRegister51
public import DistinctCycleLengths.V2K14FixCapRegister52
public import DistinctCycleLengths.V2K14FixCapRegister53
public import DistinctCycleLengths.V2K14FixCapRegister54
public import DistinctCycleLengths.V2K14FixCapRegister55
public import DistinctCycleLengths.V2K14FixCapRegister56
public import DistinctCycleLengths.V2K14FixCapRegister57
public import DistinctCycleLengths.V2K14FixCapRegister58
public import DistinctCycleLengths.V2K14FixCapRegister59
public import DistinctCycleLengths.V2K14FixCapRegister60

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

open scoped ENNReal

theorem registerChecked : readsCaps capLookup 0 cells = some 15365 := by
  unfold cells
  apply reads_append _ _ _ _ _ _ _ registeredCap60
  apply reads_append _ _ _ _ _ _ _ registeredCap59
  apply reads_append _ _ _ _ _ _ _ registeredCap58
  apply reads_append _ _ _ _ _ _ _ registeredCap57
  apply reads_append _ _ _ _ _ _ _ registeredCap56
  apply reads_append _ _ _ _ _ _ _ registeredCap55
  apply reads_append _ _ _ _ _ _ _ registeredCap54
  apply reads_append _ _ _ _ _ _ _ registeredCap53
  apply reads_append _ _ _ _ _ _ _ registeredCap52
  apply reads_append _ _ _ _ _ _ _ registeredCap51
  apply reads_append _ _ _ _ _ _ _ registeredCap50
  apply reads_append _ _ _ _ _ _ _ registeredCap49
  apply reads_append _ _ _ _ _ _ _ registeredCap48
  apply reads_append _ _ _ _ _ _ _ registeredCap47
  apply reads_append _ _ _ _ _ _ _ registeredCap46
  apply reads_append _ _ _ _ _ _ _ registeredCap45
  apply reads_append _ _ _ _ _ _ _ registeredCap44
  apply reads_append _ _ _ _ _ _ _ registeredCap43
  apply reads_append _ _ _ _ _ _ _ registeredCap42
  apply reads_append _ _ _ _ _ _ _ registeredCap41
  apply reads_append _ _ _ _ _ _ _ registeredCap40
  apply reads_append _ _ _ _ _ _ _ registeredCap39
  apply reads_append _ _ _ _ _ _ _ registeredCap38
  apply reads_append _ _ _ _ _ _ _ registeredCap37
  apply reads_append _ _ _ _ _ _ _ registeredCap36
  apply reads_append _ _ _ _ _ _ _ registeredCap35
  apply reads_append _ _ _ _ _ _ _ registeredCap34
  apply reads_append _ _ _ _ _ _ _ registeredCap33
  apply reads_append _ _ _ _ _ _ _ registeredCap32
  apply reads_append _ _ _ _ _ _ _ registeredCap31
  apply reads_append _ _ _ _ _ _ _ registeredCap30
  apply reads_append _ _ _ _ _ _ _ registeredCap29
  apply reads_append _ _ _ _ _ _ _ registeredCap28
  apply reads_append _ _ _ _ _ _ _ registeredCap27
  apply reads_append _ _ _ _ _ _ _ registeredCap26
  apply reads_append _ _ _ _ _ _ _ registeredCap25
  apply reads_append _ _ _ _ _ _ _ registeredCap24
  apply reads_append _ _ _ _ _ _ _ registeredCap23
  apply reads_append _ _ _ _ _ _ _ registeredCap22
  apply reads_append _ _ _ _ _ _ _ registeredCap21
  apply reads_append _ _ _ _ _ _ _ registeredCap20
  apply reads_append _ _ _ _ _ _ _ registeredCap19
  apply reads_append _ _ _ _ _ _ _ registeredCap18
  apply reads_append _ _ _ _ _ _ _ registeredCap17
  apply reads_append _ _ _ _ _ _ _ registeredCap16
  apply reads_append _ _ _ _ _ _ _ registeredCap15
  apply reads_append _ _ _ _ _ _ _ registeredCap14
  apply reads_append _ _ _ _ _ _ _ registeredCap13
  apply reads_append _ _ _ _ _ _ _ registeredCap12
  apply reads_append _ _ _ _ _ _ _ registeredCap11
  apply reads_append _ _ _ _ _ _ _ registeredCap10
  apply reads_append _ _ _ _ _ _ _ registeredCap9
  apply reads_append _ _ _ _ _ _ _ registeredCap8
  apply reads_append _ _ _ _ _ _ _ registeredCap7
  apply reads_append _ _ _ _ _ _ _ registeredCap6
  apply reads_append _ _ _ _ _ _ _ registeredCap5
  apply reads_append _ _ _ _ _ _ _ registeredCap4
  apply reads_append _ _ _ _ _ _ _ registeredCap3
  apply reads_append _ _ _ _ _ _ _ registeredCap2
  apply reads_append _ _ _ _ _ _ _ registeredCap1
  exact registeredCap0

theorem capCharge (i : CellIndex) :
    fixedCharge i = ENNReal.ofReal ((capLookup i.val : ℝ)/(10^23:ℝ)) := by
  have hi : i.val < cells.length := by rw [cell_count]; exact i.isLt
  have eq := reads_entry capLookup 0 15365 i.val 0 cells registerChecked hi
  simp only [Nat.zero_add] at eq
  have castEq := congrArg (fun z : Int => ENNReal.ofReal ((z:ℝ)/(10^23:ℝ))) eq.symm
  simpa only [fixedCharge,Ledger.scale,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using castEq

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
