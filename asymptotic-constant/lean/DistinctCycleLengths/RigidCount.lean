module
public import DistinctCycleLengths.RigidDeletionRun

/-! Explicit constants in the rigid count once the external disjoint-edge
and removable-edge facts in `DeletionInputs` are available. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open scoped Classical

theorem rigid_count_from_pairs (H : ApexInputs) (F : Skeleton) :
    (∀ e f : F.Edge, e ≠ f → apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card) ∧
    (∀ e : F.Edge, apexNumber F.graph * sizeRank F.graph ≤ 4000*(markedCycles F.graph e).card) ∧
    apexNumber F.graph * (sizeRank F.graph)^2 ≤ 4000*(actualCycles F.graph).card := by
  refine ⟨H.pairs F,?_⟩
  let a := apexNumber F.graph
  let d := maxDegree F.graph
  let s := sizeRank F.graph
  let q := (actualCycles F.graph).card
  obtain ⟨dm,ds,_⟩ := max_degree_data F.graph F.rigid
  have spos : s + 1 = a + d := by change _ = s+1-d+d; dsimp [s,d]; omega
  have deg : 3 ≤ d := dm
  have whole : a*d^2 ≤ 4*q := total_degree F.graph F.rigid
  have each (e : F.Edge) : a*d ≤ 4*(markedCycles F.graph e).card :=
    marked_degree_from_pairs F.graph F.rigid (H.pairs F) e
  by_cases small : a < 48
  · have cmp : s ≤ 17*d := by omega
    constructor
    · intro e
      have h := Nat.mul_le_mul_left a cmp
      change a*s ≤ _
      nlinarith only [h,each e]
    · have cmp2 := Nat.pow_le_pow_left cmp 2
      have h := Nat.mul_le_mul_left a cmp2
      change a*s^2 ≤ 4000*q
      nlinarith only [h,whole]
  · let k := a/12
    let r := a/2
    have rbig : 7≤r := by dsimp [r]; omega
    have kbig : a≤24*k := by dsimp [k]; omega
    have half : a≤3*r := by dsimp [r]; omega
    have runs : r+3*k+3*k≤a := by dsimp [r,k]; omega
    have sq : a^2 ≤ 72*(k*r) := by
      have x := Nat.mul_le_mul kbig half
      nlinarith only [x]
    have cube : a^3 ≤ 1728*(k*(k*r)) := by
      have x := Nat.mul_le_mul kbig sq
      nlinarith only [x]
    have both := total_run_from_pairs H rbig k k F runs
    change k*(k*r) ≤ q at both
    constructor
    · intro e
      have marked := marked_run_from_pairs H rbig k F e (by change _ ≤ a; omega)
      have de := each e
      have sprod := Nat.mul_le_mul_left a (show s ≤ a+d by omega)
      change a*s ≤ _
      nlinarith only [marked,sq,de,sprod]
    · have s2 := Nat.pow_le_pow_left (show s ≤ a+d by omega) 2
      have h : (a+d)^2 ≤ 2*(a^2+d^2) := by
        by_cases ad : a ≤ d
        · nlinarith only [Nat.mul_le_mul_left (d-a) ad, Nat.sub_add_cancel ad]
        · have da := Nat.le_of_not_ge ad
          nlinarith only [Nat.mul_le_mul_left (a-d) da, Nat.sub_add_cancel da]
      have sprod := Nat.mul_le_mul_left a (s2.trans h)
      change a*s^2 ≤ 4000*q
      nlinarith only [sprod,cube,both,whole]

theorem rigid_count (H : DeletionInputs) (F : Skeleton) :
    (∀ e f : F.Edge, e ≠ f → apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card) ∧
    (∀ e : F.Edge, apexNumber F.graph * sizeRank F.graph ≤ 4000*(markedCycles F.graph e).card) ∧
    apexNumber F.graph * (sizeRank F.graph)^2 ≤ 4000*(actualCycles F.graph).card :=
  rigid_count_from_pairs H.apexInputs F

end DistinctCycleLengths.RigidApex
