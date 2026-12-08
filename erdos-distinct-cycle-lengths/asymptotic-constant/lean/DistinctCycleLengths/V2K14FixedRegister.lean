module
public import DistinctCycleLengths.CurrentPhysicalCells
public import DistinctCycleLengths.V2K14FixedRegisterScan

/-! A pass over the original coarse register identifies each fixed residual
with the units used for the independent quadratic-maximum checks. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile

theorem reads_entry (cap : Nat → Nat) (k z i : Nat) (x : Int) (cs : List (Int × Int))
    (ok : readsCaps cap k cs = some z) (hi : i < cs.length) :
    (cap (k+i) : Int) = scale-(layerEntries x cs i).1 := by
  induction cs generalizing k x i with
  | nil => simp at hi
  | cons p cs ih =>
    obtain ⟨d,v⟩ := p
    simp only [readsCaps] at ok
    split at ok <;> rename_i h
    · cases i with
      | zero => simpa [layerEntries,scale] using h
      | succ i =>
        have bound : i<cs.length := by simpa using hi
        simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1 i,layerEntries]
          using ih (k+1) i (x+d) ok bound
    · contradiction

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
