import Q4.Candidate.ConvexBackground

/-! The cited two-page complete-graph theorem is stated for positive orders.
The empty case needed by the convenient all-natural-number interface is
proved locally, so it is not an extra demand on that external theorem. -/
namespace Q4.Candidate.ExternalConvexInterface
open Q4.Candidate.ConvexBackground Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteClassEnergy

theorem convexEnergy_zero (chi : Inner 0→Bool) : convexEnergy 0 chi=0 := by
  have : IsEmpty (Inner 0) := ⟨fun e => Fin.elim0 e.val.1⟩
  simp [convexEnergy,halfSum]

theorem convexOptimum_zero : ConvexOptimum 0 (knownZ 0) := by
  constructor
  · intro chi
    simp [knownZ,convexEnergy_zero]
  · exact ⟨fun _ => false,by simp [knownZ,convexEnergy_zero]⟩

theorem all_orders_of_positive
    (h : ∀n, 0<n → ConvexOptimum n (knownZ n)) :
    ∀n, ConvexOptimum n (knownZ n) := by
  intro n
  cases n with
  | zero => exact convexOptimum_zero
  | succ n => exact h (n+1) (Nat.succ_pos n)

#print axioms convexEnergy_zero
#print axioms convexOptimum_zero
#print axioms all_orders_of_positive
end Q4.Candidate.ExternalConvexInterface
