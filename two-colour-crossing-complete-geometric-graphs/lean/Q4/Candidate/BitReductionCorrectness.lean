import Q4.Candidate.BitReductionSemantic

set_option maxRecDepth 4096

/-! Semantic correctness for the concrete word-list reduction, including the
actual common-denominator integerization program. The only external theorem
parameter in the final reduction statements is the convex optimum formula. -/
namespace Q4.Candidate.BitReduction
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.IntegerCoordinateBits
open Q4.Candidate.ConvexSeparation Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteInput Q4.Candidate.ConvexBackground
open Q4.Candidate.IntegerCoordinates

theorem decoded_length {N : ℕ} (ps : List RawPoint) (coords : Fin N→Point)
    (h : ps.map RawPoint.decode=List.ofFn coords) : ps.length=N := by
  simpa only [List.length_map,List.length_ofFn] using congrArg List.length h

theorem rawCoordinates_eq_of_map (ps : List RawPoint) (coords : Fin ps.length→Point)
    (h : ps.map RawPoint.decode=List.ofFn coords) : rawCoordinates ps=coords := by
  funext i
  have he := congrArg (fun xs : List Point => xs[i.val]?) h
  simpa only [List.getElem?_map,List.getElem?_ofFn,List.getElem?_eq_getElem i.isLt,
    Option.map_some,dite_eq_left i.isLt,Option.some.injEq,rawCoordinates,List.get_eq_getElem] using he

/-- Equality of decoded ordered lists transports all free edge colorings.
Eliminating the length equality first avoids an unproved reindexing premise. -/
theorem rawCoordinates_transfer {N : ℕ} (ps : List RawPoint) (coords : Fin N→Point)
    (h : ps.map RawPoint.decode=List.ofFn coords) (K : ℤ) (P : Prop)
    (hi : Function.Injective coords) (hg : GeneralPosition (Finset.univ.image coords))
    (ht : (∃chi : Inner N→Bool,(Q4.monoCount (plainPairs coords).toList chi:ℤ)≤K) ↔ P) :
    Function.Injective (rawCoordinates ps) ∧ GeneralPosition (Finset.univ.image (rawCoordinates ps)) ∧
    ((∃chi : Inner ps.length→Bool,(Q4.monoCount (plainPairs (rawCoordinates ps)).toList chi:ℤ)≤K) ↔ P) := by
  have hl := decoded_length ps coords h
  subst N
  rw [rawCoordinates_eq_of_map ps coords h]
  exact ⟨hi,hg,ht⟩

theorem integerCoordinates_transfer (ps : List RawPoint) (hv : ∀p∈ps,p.Valid) (K : ℤ) (P : Prop)
    (hi : Function.Injective (rawCoordinates ps))
    (hg : GeneralPosition (Finset.univ.image (rawCoordinates ps)))
    (ht : (∃chi : Inner ps.length→Bool,
      (Q4.monoCount (plainPairs (rawCoordinates ps)).toList chi:ℤ)≤K) ↔ P) :
    Function.Injective (integerOutputCoordinates ps) ∧
    GeneralPosition (Finset.univ.image (fun i => fromInt (integerOutputCoordinates ps i))) ∧
    ((∃chi : Inner ps.length→Bool,
      (Q4.monoCount (plainPairs (fun i => fromInt (integerOutputCoordinates ps i))).toList chi:ℤ)≤K) ↔ P) :=
  ⟨integerOutputCoordinates_injective ps hv hi,integerOutputCoordinates_generalPosition ps hv hg,
    (integerOutputCoordinates_threshold ps hv K).trans ht⟩

theorem run_length (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord) :
    (run x hn k).result.points.length=EffectiveReduction.size x.n hn x.permutation :=
  decoded_length _ (EffectiveReduction.outputCoordinates x.n hn x.permutation) (run_decode x hn k).1

/-- The actual word program produces a legitimate complete drawing, and its
signed threshold is equivalent to the source MaxCut question. Every edge
coloring in the target remains free. -/
theorem run_correct (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord)
    (hconvex : ∀m,ConvexOptimum m (knownZ m)) :
    let out := (run x hn k).result
    Function.Injective (rawCoordinates out.points) ∧
    GeneralPosition (Finset.univ.image (rawCoordinates out.points)) ∧
    ((∃chi : Inner out.points.length→Bool,
      (Q4.monoCount (plainPairs (rawCoordinates out.points)).toList chi:ℤ)≤out.threshold.decode) ↔
      ∃psi : Fin x.n→Bool,
        k.decode≤(Q4.cutCount (SourceSelectedEdges.sourcePairs x.permutation).toList psi:ℤ)) := by
  have hd := run_decode x hn k
  have hc := EffectiveReduction.deterministic_reduction x.n hn x.permutation k.decode hconvex
  dsimp only
  rw [hd.2]
  exact rawCoordinates_transfer _ (EffectiveReduction.outputCoordinates x.n hn x.permutation) hd.1
    _ _ hc.2.1 hc.2.2.1 hc.2.2.2.2.2.2

/-- Applying the concrete binary integerization algorithm preserves legality
and the same exact threshold equivalence, including negative source thresholds.
`integerOutputCoordinates` reads the actual list returned by `integerize`. -/
theorem run_integer_correct (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord)
    (hconvex : ∀m,ConvexOptimum m (knownZ m)) :
    let out := (run x hn k).result
    Function.Injective (integerOutputCoordinates out.points) ∧
    GeneralPosition (Finset.univ.image (fun i => fromInt (integerOutputCoordinates out.points i))) ∧
    ((∃chi : Inner out.points.length→Bool,
      (Q4.monoCount (plainPairs (fun i => fromInt (integerOutputCoordinates out.points i))).toList chi:ℤ)
        ≤out.threshold.decode) ↔
      ∃psi : Fin x.n→Bool,
        k.decode≤(Q4.cutCount (SourceSelectedEdges.sourcePairs x.permutation).toList psi:ℤ)) := by
  have hc := run_correct x hn k hconvex
  exact integerCoordinates_transfer _ (run_valid x hn k) _ _ hc.1 hc.2.1 hc.2.2

theorem integerize_length (ps : List RawPoint) : (integerize ps).result.length=ps.length :=
  clearPoints_length (denominatorProduct ps).result ps

theorem run_integer_length (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord) :
    (integerize (run x hn k).result.points).result.length=
      EffectiveReduction.size x.n hn x.permutation :=
  (integerize_length _).trans (run_length x hn k)

end Q4.Candidate.BitReduction

#print axioms Q4.Candidate.BitReduction.rawCoordinates_eq_of_map
#print axioms Q4.Candidate.BitReduction.rawCoordinates_transfer
#print axioms Q4.Candidate.BitReduction.integerCoordinates_transfer
#print axioms Q4.Candidate.BitReduction.run_length
#print axioms Q4.Candidate.BitReduction.run_correct
#print axioms Q4.Candidate.BitReduction.run_integer_correct
#print axioms Q4.Candidate.BitReduction.run_integer_length
