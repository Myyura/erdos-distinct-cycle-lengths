module
public import DistinctCycleLengths.V2KernelTable

/-! Rational verification of a diagonal interpolation: each listed
cycle has one common weight, with a possibly different intercept in
the two states. The convex recipes refer to a fixed verified palette. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Mesh
noncomputable section

def diagonalRowOK {m n} (G : Edges m n) (P : ℕ → QR) (r : KRow m n) : Bool :=
  r.valid G P && decide (r.prices.1.1 = r.prices.2.1)

def diagonalCheck {m n k} (G : Edges m n) (P : ℕ → QR) (rows : Fin k → KRow m n) : Bool :=
  decide ((∀ i, diagonalRowOK G P (rows i) = true) ∧
    (∀ i j, (rows i).edges = (rows j).edges → i = j) ∧
    (∀ s e, rowLoad rows s e = 1) ∧
    2 * ((m : ℚ) - n + 1) ≤ rowHeight rows)

theorem diagonalCheck_sound {m n k} (G : Edges m n) (P : ℕ → QR)
    (palette : ∀ i, Usable (pairOf (P i))) (rows : Fin k → KRow m n)
    (ok : diagonalCheck G P rows = true) : Coverage G stateMass kernelPaying := by
  obtain ⟨valid, unique, loads, budget⟩ := of_decide_eq_true ok
  apply physical_table G P palette rows ?_ (fun i j h => unique i j h) loads budget
  intro i
  have row := valid i
  simp only [diagonalRowOK,Bool.and_eq_true] at row
  exact row.1

end
end DistinctCycleLengths.V2.TwoState.Hull
