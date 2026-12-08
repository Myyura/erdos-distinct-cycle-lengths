module
public import DistinctCycleLengths.V2BandGroupSound

/-! A slot histogram with a bijection to the physical cycle words has
the multiplicities used by the cellwise density calculation. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis
open V2K14.Ledger V2K14Fixed V2MaskGraph

theorem sumEnds_eq (ws : List (ℕ×ℕ)) (w : ℕ) :
    sumEnds ws w = (maskSum Prod.fst ws w,maskSum Prod.snd ws w) := by
  induction ws generalizing w with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨l,r⟩; by_cases b : w.testBit 0 <;> simp [sumEnds,maskSum,b,ih]

theorem physical_slots (r : AffineRow) (w : ℕ) :
    canonicalSlots (toSlots r (endpointPair r w)) = slots (320/r.edgeDen) r.weights w := by
  unfold slots canonicalSlots toSlots endpointPair
  rw [sumEnds_eq]
  by_cases h : maskSum Prod.fst r.weights w ≤ maskSum Prod.snd r.weights w
  · simp [min_eq_left h,max_eq_right h,min_eq_left (Nat.mul_le_mul_left _ h),max_eq_right (Nat.mul_le_mul_left _ h)]
  · have k := Nat.le_of_not_ge h
    simp [min_eq_right k,max_eq_left k,min_eq_right (Nat.mul_le_mul_left _ k),max_eq_left (Nat.mul_le_mul_left _ k)]

theorem canonical_masks (a : Shape) (h : a.checked) (u : (a.basis.map Prod.fst).Nodup)
    (t : ℕ) (ok : a.tapeOK t) : (a.complete h u).data.masks =
      (indices (2^a.basis.length) t).map (wordAt a.basis) := by
  have same : (a.spectrum h (a.masks t)).wordsOK := (a.fromTape h u t ok).words
  have eq := (beq_iff_eq.mp same).symm
  change ((V2XorCatalogue.span (a.generators h)).filter (scopedTest (a.generators h))) = _
  rw [show _ = a.masks t from eq]
  have actual := chosen_values (words a.basis) t (wordAt a.basis) (fun _ b => wordAt_eq _ b)
  simpa [Shape.masks,words_length] using actual

theorem chosen_all (xs : List ℕ) : chosen xs (2^xs.length-1) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have shift : (2^(xs.length+1)-1) >>> 1 = 2^xs.length -1 := by
      rw [Nat.shiftRight_eq_div_pow,Nat.pow_succ]; have pos : 0 < 2^xs.length := Nat.two_pow_pos _
      omega
    have head : (2^(xs.length+1)-1).testBit 0 = true := by simp
    simp [chosen,head,shift,ih]

theorem explicit_masks (xs : List ℕ) : xs = (indices xs.length (2^xs.length-1)).map (fun i => xs.toArray[i]?.getD 0) := by
  rw [←chosen_all xs] at ⊢
  conv_rhs => rw [chosen_all]
  exact chosen_values xs _ _ (fun i hi => by simp [hi])

theorem physical_grouped (r : AffineRow) (ms : List ℕ) (n t : ℕ) (word : ℕ → ℕ)
    (enumeration : ms = (indices n t).map word) (gs : List BandGroup)
    (marked : marks (gs.flatMap BandGroup.indices) 0 = some t)
    (ends : gs.all (groupCheck n (fun i => slots (320/r.edgeDen) r.weights (word i))))
    (sorted : gs.all (fun g => decide (g.ends.1 ≤ g.ends.2))) :
    grouped (ms.map (fun w => toSlots r (endpointPair r w))) (gs.map BandGroup.toGroup) := by
  have canon (g : BandGroup) (hg : g ∈ gs) : canonicalSlots g.ends = g.ends := by
    have ord := of_decide_eq_true (List.all_eq_true.mp sorted g hg)
    simp [canonicalSlots,min_eq_left ord,max_eq_right ord]
  have groups := group_perm gs n t _ marked ends canon
  unfold grouped
  rw [enumeration]
  simpa [List.map_map,Function.comp_def,physical_slots] using groups

end DistinctCycleLengths.RawBasis
