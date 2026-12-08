import Q4.Candidate.EffectiveReduction

/-! The source permutation is supplied as an explicit finite table, rather
than as a unit-cost function oracle. Its length is part of the input size.
This module connects that representation to the deterministic evaluator. -/
namespace Q4.Candidate.EncodedReduction
open Q4.Candidate.ConvexSeparation Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteInput Q4.Candidate.ConvexBackground
open Q4.Candidate.ProgramPlacement Q4.Candidate.IntegerCoordinates
open Q4.Candidate.EffectiveReduction

structure PermutationInput where
  n : ℕ
  order : List (Fin n)
  nodup : order.Nodup
  complete : ∀v, v∈order

theorem PermutationInput.length (x : PermutationInput) : x.order.length=x.n := by
  have he : x.order.toFinset=Finset.univ := by
    ext v
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact x.complete v
  rw [←List.toFinset_card_of_nodup x.nodup,he,Finset.card_univ,Fintype.card_fin]

def PermutationInput.permutation (x : PermutationInput) : Equiv.Perm (Fin x.n) :=
  (finCongr x.length).symm.trans (x.nodup.getEquivOfForallMemList x.order x.complete)

/-- A table cell has one delimiter and its binary magnitude. The threshold
has a sign and a delimiter. Multiplying by a constant accommodates a flat
prefix encoding of these nested lists. -/
def inputBits (x : PermutationInput) (k : ℤ) : ℕ :=
  2+k.natAbs.size+(x.order.map (fun v => v.val.size+1)).sum

private theorem length_le_sum_sizes {α : Type*} (f : α→ℕ) (xs : List α) :
    xs.length≤(xs.map (fun a => f a+1)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

theorem vertices_le_inputBits (x : PermutationInput) (k : ℤ) : x.n ≤ inputBits x k := by
  have h := length_le_sum_sizes (fun v : Fin x.n => v.val.size) x.order
  rw [x.length] at h
  unfold inputBits
  omega

theorem threshold_bits_le_inputBits (x : PermutationInput) (k : ℤ) :
    k.natAbs.size ≤ inputBits x k := by unfold inputBits; omega

def integerOutput (x : PermutationInput) (hn : 1≤x.n) :
    Fin (size x.n hn x.permutation)→Q4.CleanWire.Point :=
  integerCoordinates (outputCoordinates x.n hn x.permutation)

/-- Positive common-denominator scaling preserves the exact threshold and
every coloring, for the deterministic table-input construction itself. -/
theorem deterministic_integer_reduction (x : PermutationInput) (hn : 1≤x.n) (k : ℤ)
    (hconvex : ∀m, ConvexOptimum m (knownZ m)) :
    let N := size x.n hn x.permutation
    let coords := integerOutput x hn
    let K := outputThreshold x.n hn x.permutation k
    N≤3*(2^4270*(inputBits x k+1)^28)^5 ∧
    Function.Injective coords ∧
    GeneralPosition (Finset.univ.image (fun v => fromInt (coords v))) ∧
    (∀v, (coords v).1.natAbs≤2^((2*N+1)*(2^17*(2^4270*(inputBits x k+1)^28)^10)) ∧
      (coords v).2.natAbs≤2^((2*N+1)*(2^17*(2^4270*(inputBits x k+1)^28)^10))) ∧
    K.natAbs≤32*N^20*(k.natAbs+1) ∧
    K.natAbs.size≤5+20*N.size+(k.natAbs+1).size ∧
    ((∃chi : Inner N→Bool,
      (Q4.monoCount (plainPairs (fun v => fromInt (coords v))).toList chi:ℤ)≤K) ↔
      ∃psi : Fin x.n→Bool, k≤(Q4.cutCount (SourceSelectedEdges.sourcePairs x.permutation).toList psi:ℤ)) := by
  have h := deterministic_reduction x.n hn x.permutation k hconvex
  have hnL := vertices_le_inputBits x k
  have ht : 2^4270*(x.n+1)^28≤2^4270*(inputBits x k+1)^28 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hcoord := Nat.mul_le_mul_left (2^17) (Nat.pow_le_pow_left ht 10)
  have hb : ∀v, BinaryPoint (2^17*(2^4270*(inputBits x k+1)^28)^10)
      (outputCoordinates x.n hn x.permutation v) := fun v =>
    ConstructedReduction.binaryPoint_mono hcoord (h.2.2.2.1 v)
  refine ⟨h.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 5)),
    integerCoordinates_injective _ h.2.1,integerCoordinates_generalPosition _ h.2.2.1,
    ?_,h.2.2.2.2.1,h.2.2.2.2.2.1,?_⟩
  · exact integerCoordinates_bound _ hb
  · exact (integerCoordinates_threshold _ _).trans h.2.2.2.2.2.2

#print axioms PermutationInput.length
#print axioms vertices_le_inputBits
#print axioms threshold_bits_le_inputBits
#print axioms deterministic_integer_reduction
end Q4.Candidate.EncodedReduction
