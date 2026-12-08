import Q4.Candidate.IntegerCoordinateBits

/-! The output of the concrete binary integerization algorithm preserves
the whole complete drawing, every free edge coloring and the same threshold. -/
namespace Q4.Candidate.IntegerCoordinateBits
open Q4.Candidate.InsertionBit Q4.Candidate.ConvexSeparation
open Q4.Candidate.IntegerCoordinates Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteInput

def rawCoordinates (ps : List RawPoint) (i : Fin ps.length) : Point := (ps.get i).decode

def integerOutputCoordinates (ps : List RawPoint) (i : Fin ps.length) : Q4.CleanWire.Point :=
  ((integerize ps).result.get ⟨i.val,by rw [show (integerize ps).result.length=ps.length from clearPoints_length _ _]; exact i.isLt⟩).decode

theorem integerOutputCoordinates_cast (ps : List RawPoint) (hv : ∀p∈ps,p.Valid) (i : Fin ps.length) :
    fromInt (integerOutputCoordinates ps i)=dilate (productValue ps:ℚ) (rawCoordinates ps i) := by
  have h := congrArg (fun xs : List Point => xs[i.val]?) (integerize_decode ps hv)
  have hi : i.val<(integerize ps).result.length := by
    rw [show (integerize ps).result.length=ps.length from clearPoints_length _ _]
    exact i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt,
    Option.map_some,Option.some.injEq] at h
  exact h

theorem integerOutputCoordinates_properCross (ps : List RawPoint) (hv : ∀p∈ps,p.Valid)
    (a b c d : Fin ps.length) :
    ProperCross (fromInt (integerOutputCoordinates ps a)) (fromInt (integerOutputCoordinates ps b))
      (fromInt (integerOutputCoordinates ps c)) (fromInt (integerOutputCoordinates ps d)) ↔
      ProperCross (rawCoordinates ps a) (rawCoordinates ps b) (rawCoordinates ps c) (rawCoordinates ps d) := by
  simp only [integerOutputCoordinates_cast ps hv]
  exact properCross_dilate _ (by exact_mod_cast productValue_pos ps hv) _ _ _ _

theorem integerOutputCoordinates_pairs (ps : List RawPoint) (hv : ∀p∈ps,p.Valid) :
    plainPairs (fun i => fromInt (integerOutputCoordinates ps i))=plainPairs (rawCoordinates ps) := by
  classical
  apply Finset.filter_congr
  intro p _
  simp only [plainCross,integerOutputCoordinates_properCross ps hv]

theorem integerOutputCoordinates_monoCount (ps : List RawPoint) (hv : ∀p∈ps,p.Valid)
    (chi : Inner ps.length→Bool) :
    Q4.monoCount (plainPairs (fun i => fromInt (integerOutputCoordinates ps i))).toList chi=
      Q4.monoCount (plainPairs (rawCoordinates ps)).toList chi := by
  rw [integerOutputCoordinates_pairs ps hv]

theorem integerOutputCoordinates_threshold (ps : List RawPoint) (hv : ∀p∈ps,p.Valid) (K : ℤ) :
    (∃chi : Inner ps.length→Bool,
      (Q4.monoCount (plainPairs (fun i => fromInt (integerOutputCoordinates ps i))).toList chi:ℤ)≤K) ↔
    (∃chi : Inner ps.length→Bool,(Q4.monoCount (plainPairs (rawCoordinates ps)).toList chi:ℤ)≤K) := by
  simp only [integerOutputCoordinates_monoCount ps hv]

theorem integerOutputCoordinates_injective (ps : List RawPoint) (hv : ∀p∈ps,p.Valid)
    (hi : Function.Injective (rawCoordinates ps)) : Function.Injective (integerOutputCoordinates ps) := by
  intro i j h
  have he := congrArg fromInt h
  simp only [integerOutputCoordinates_cast ps hv] at he
  exact hi (dilate_injective _ (by exact_mod_cast (Nat.ne_of_gt (productValue_pos ps hv))) he)

theorem integerOutputCoordinates_generalPosition (ps : List RawPoint) (hv : ∀p∈ps,p.Valid)
    (hgp : GeneralPosition (Finset.univ.image (rawCoordinates ps))) :
    GeneralPosition (Finset.univ.image (fun i => fromInt (integerOutputCoordinates ps i))) := by
  have he : (fun i => fromInt (integerOutputCoordinates ps i))=
      dilate (productValue ps:ℚ) ∘ rawCoordinates ps := by
    funext i
    exact integerOutputCoordinates_cast ps hv i
  rw [he,←Finset.image_image]
  exact generalPosition_dilate _ (by exact_mod_cast productValue_pos ps hv) _ hgp

#print axioms integerOutputCoordinates_cast
#print axioms integerOutputCoordinates_pairs
#print axioms integerOutputCoordinates_monoCount
#print axioms integerOutputCoordinates_threshold
#print axioms integerOutputCoordinates_injective
#print axioms integerOutputCoordinates_generalPosition
end Q4.Candidate.IntegerCoordinateBits
