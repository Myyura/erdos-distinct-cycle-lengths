module
public import DistinctCycleLengths.V2K14BandCredit
public import DistinctCycleLengths.V2K14ReservoirBands

/-! From a moving affine graph and its complete list of cycle masks to the
rounded integral debit in its original ledger row. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open V2K14Fixed V2MaskGraph V2XorCatalogue Mesh MetricFamily Finset MeasureTheory Set
open scoped ENNReal Classical

def affineMass (r : AffineRow) : ℚ := (33323/50000)*r.massNum/r.massDen

def feeOnMask (r : AffineRow) (w : ℕ) : ℚ :=
  let p := endpointPair r w
  let k := 320/r.edgeDen
  fee (k * min p.1 p.2) (k * max p.1 p.2)

def netOfMasks (p : AffineRow × Spectrum.Verified) : ℚ :=
  p.1.gain-(p.2.data.masks.map (fun w => affineMass p.1*feeOnMask p.1 w)).sum

def matchesCredit (p : AffineRow × Spectrum.Verified) : Bool :=
  decide (320/p.1.edgeDen*p.1.edgeDen=320) &&
    ((reference p.1.sourceIndex).map Totals.profit == some ⌊(10:ℚ)^23*netOfMasks p⌋)

private theorem maskIntegral (r : AffineRow) (w : ℕ) (valid : r.valid)
    (scale : 320/r.edgeDen*r.edgeDen=320)
    (different : (endpointPair r w).1 ≠ (endpointPair r w).2) :
    (∫ t, V2Completion.completionValue t ∂r.law.map (lengthOn (decode r.edges w))) =
      (affineMass r*feeOnMask r w:ℚ) := by
  let p := endpointPair r w
  have mass : r.weight = (affineMass r:ℝ) := by simp [affineMass,AffineRow.weight,AffineRow.scale]
  have pos : 0 ≤ affineMass r := by unfold affineMass; positivity
  have den : 0 < r.edgeDen := by
    simp only [AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.2.1
  let k := 320/r.edgeDen
  have kpos : 0 < k := by
    by_contra! h
    have z : k=0 := Nat.eq_zero_of_le_zero h
    change k*r.edgeDen=320 at scale
    simp [z] at scale
  have castscale : (k:ℝ)*(r.edgeDen:ℝ)=320 := by exact_mod_cast scale
  have eqn (a : ℕ) : AffineRow.scale*a/r.edgeDen = tick*((k*a:ℕ):ℝ) := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr den.ne')).mpr
    push_cast
    unfold tick AffineRow.scale
    calc
      _ = (33323/16000000:ℝ)*a*320 := by ring
      _ = _ := by rw [←castscale]; ring
  rw [r.cycle_law,band_integer r valid,←endpointPair_eq,integerBand,ite_eq_right different,
    eqn,eqn,mass]
  change _ = ((affineMass r * fee (k*min p.1 p.2) (k*max p.1 p.2) : ℚ):ℝ)
  rcases lt_or_gt_of_ne different with lt|gt
  · have h : k*p.1 < k*p.2 := Nat.mul_lt_mul_of_pos_left lt kpos
    simpa only [min_eq_left lt.le,max_eq_right lt.le,Mixture.band,Rat.cast_natCast,p,k] using
      marginal_fee (affineMass r) _ _ pos h
  · have h : k*p.2 < k*p.1 := Nat.mul_lt_mul_of_pos_left gt kpos
    rw [Mixture.swap]
    simpa only [min_eq_right gt.le,max_eq_left gt.le,Mixture.band,Rat.cast_natCast,p,k] using
      marginal_fee (affineMass r) _ _ pos h

private theorem debit_sum (p : AffineRow × Spectrum.Verified)
    (valid : p.1.valid) (aligned : Spectrum.aligned p.1 p.2) (clear : clearsReservoir p)
    (scale : 320/p.1.edgeDen*p.1.edgeDen=320) :
    ∑ C ∈ Mesh.cycles p.1.graph, ∫ t, V2Completion.completionValue t ∂p.1.law.map (lengthOn C) =
      ((p.2.data.masks.map (fun w => affineMass p.1*feeOnMask p.1 w)).sum : ℚ) := by
  let a := p.2.data
  have same : layout a.shape.graph = layout p.1.graph := beq_iff_eq.mp aligned
  have full := transfer _ _ same _ (a.sound p.2.topology p.2.words)
  have size : a.shape.endpoints.length = p.1.edges := by
    simpa [layout] using congrArg (fun t => t.2.length) same
  have bounded := a.masks_bounded p.2.topology p.2.words
  have nd : (a.masks.map (decode p.1.edges)).Nodup := List.Nodup.map_on
    (fun x hx y hy eq => decode_injective_of_lt (size ▸ bounded x hx) (size ▸ bounded y hy) eq) p.2.distinct
  rw [←full,List.sum_toFinset _ nd]
  simp only [List.map_map,Rat.cast_list_sum,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have ok : clearPair p.1 (endpointPair p.1 w) := List.all_eq_true.mp clear w hw
  exact maskIntegral p.1 w valid scale (of_decide_eq_true ok).1

theorem actual_affine_credit {p : AffineRow × Spectrum.Verified}
    (valid : p.1.valid) (aligned : Spectrum.aligned p.1 p.2) (clear : clearsReservoir p)
    (check : matchesCredit p) :
    ∃ s, rows[p.1.sourceIndex]? = some s ∧ (s.profit:ℝ)/10^23 ≤
      2*((p.1.edges+1-p.1.vertices:ℕ):ℝ)*p.1.law.real univ -
        (∫ w, lengthOn univ w ∂p.1.law) -
        ∑ C ∈ Mesh.cycles p.1.graph, ∫ t, V2Completion.completionValue t ∂p.1.law.map (lengthOn C) := by
  simp only [matchesCredit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,reference_eq] at check
  rw [p.1.row_gain,debit_sum p valid aligned clear check.1]
  cases h : rows[p.1.sourceIndex]? with
  | none => simp [h] at check
  | some s =>
    refine ⟨s,rfl,?_⟩
    have eqn : s.profit = ⌊(10:ℚ)^23*netOfMasks p⌋ := by simpa [h] using check.2
    have bound := Int.floor_le ((10:ℚ)^23*netOfMasks p)
    rw [←eqn] at bound
    have real : (s.profit:ℝ) ≤ 10^23*(netOfMasks p:ℝ) := by exact_mod_cast bound
    simp only [netOfMasks,Rat.cast_sub] at real
    linarith

end DistinctCycleLengths.V2K14.Ledger
