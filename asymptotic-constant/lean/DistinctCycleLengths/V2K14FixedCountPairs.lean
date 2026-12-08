module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14MovingHistogramCore

/-! A finite multiset check for small explicit cycle spectra. The
permutation proof uses only that insertion preserves multiplicities. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine

def orderedPair (p : Nat × Nat) := (min p.1 p.2,max p.1 p.2)
def pairLE (a b : Nat × Nat) := decide (a.1<b.1 ∨ a.1=b.1 ∧ a.2≤b.2)
def expandGroup (g : SlotGroup) := List.replicate g.copies (orderedPair g.ends)

def insertPair (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q::qs => if pairLE p q then p::q::qs else q::insertPair p qs

def sortPairs : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p::ps => insertPair p (sortPairs ps)

private theorem insert_perm (p : Nat × Nat) (xs : List (Nat × Nat)) : (insertPair p xs).Perm (p::xs) := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [insertPair]
    split
    · rfl
    · exact (ih.cons q).trans (.swap _ _ _)

private theorem sort_perm (xs : List (Nat × Nat)) : (sortPairs xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => exact (insert_perm p (sortPairs ps)).trans (ih.cons p)

def matchPairs (weights : List (Nat × Nat)) (masks : List Nat) (groups : List SlotGroup) : Bool :=
  (sortPairs (masks.map (fun w => orderedPair (RawBasis.sumEnds weights w)))) ==
    sortPairs (groups.flatMap expandGroup)

theorem matchPairs_sound (weights : List (Nat × Nat)) (masks : List Nat) (groups : List SlotGroup)
    (ok : matchPairs weights masks groups) :
    (masks.map (fun w => orderedPair (RawBasis.sumEnds weights w))).Perm (groups.flatMap expandGroup) := by
  have same := beq_iff_eq.mp ok
  exact (sort_perm _).symm.trans (same ▸ sort_perm _)

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
