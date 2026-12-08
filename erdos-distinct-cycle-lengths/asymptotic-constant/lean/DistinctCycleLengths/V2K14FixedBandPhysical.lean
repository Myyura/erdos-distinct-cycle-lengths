module
public import DistinctCycleLengths.V2K14FixedBandEnvelope
public import DistinctCycleLengths.V2K14FixedBandBinding
public import DistinctCycleLengths.V2K14FixedBandGroups

/-! Convert integer endpoint groups into the actual affine joint law.
The two scale factors cancel: mass and endpoint length were both scaled
by the same positive factor 33323/50000. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open Finset MeasureTheory Set V2K14Fixed MetricFamily V2MaskGraph V2XorCatalogue
open scoped ENNReal Classical
noncomputable section

def Trace.Aligned (a : Trace) (r : AffineRow) : Prop :=
  a.id=r.sourceIndex ∧ a.massNum=r.massNum ∧ a.massDen=r.massDen ∧ a.edgeDen=r.edgeDen

theorem integer_ordered (r : AffineRow) (p : Nat × Nat) :
    integerBand r (orderedPair p) = integerBand r p := by
  obtain ⟨x,y⟩ := p
  by_cases h : x≤y
  · simp [orderedPair,min_eq_left h,max_eq_right h]
  · have yx := Nat.lt_of_not_ge h
    simp only [orderedPair,min_eq_right yx.le,max_eq_left yx.le,integerBand,
      ite_eq_right yx.ne,ite_eq_right yx.ne',V2Affine.intervalLaw]
    rw [abs_inv,abs_inv,abs_sub_comm,min_comm,max_comm]

private theorem den_pos (s : Sweep) (n : Nat) (cap : Nat→Nat) (npos : 0<n)
    (checks : ∀j<n,rawOK s cap j) (i : Nat) (hi : i<n+1) : 0<(s.knot i).denominator := by
  by_cases small : i<n
  · exact (raw_geometry s cap i (checks i small)).1
  · have pred : i-1<n := by omega
    have h := (raw_geometry s cap (i-1) (checks _ pred)).2.1
    rwa [show i-1+1=i by omega] at h

private theorem endpoint (k : Knot) (den e : Nat) (pos : 0<den) (kp : 0<k.denominator)
    (eq : e*k.denominator=k.numerator*den) : k.time = AffineRow.scale*e/den := by
  have de : (0:ℝ)<den := by exact_mod_cast pos
  have kd : (0:ℝ)<k.denominator := by exact_mod_cast kp
  have er : (e:ℝ)*k.denominator = (k.numerator:ℝ)*den := by exact_mod_cast eq
  unfold Knot.time Knot.coord AffineRow.scale
  field_simp; linarith only [er]

private theorem exact_group (a : Trace) (s : Sweep) (v : a.Valid s) (r : AffineRow) (ar : a.Aligned r)
    (n : Nat) (cap : Nat→Nat) (size : s.knots=n+1) (npos : 0<n) (checks : ∀j<n,rawOK s cap j)
    (i : Fin a.bands) :
    (a.band i.val).copies • integerBand r ((a.band i.val).a,(a.band i.val).b) =
      volume.withDensity ((a.interval s i.val).indicator (fun _ => ENNReal.ofReal (a.rate*(a.band i.val).units))) := by
  let b := a.band i.val
  have cert := v.bands i.val i.isLt
  simp only [Trace.bandOK,decide_eq_true_eq] at cert
  obtain ⟨ord,ind,u,charge,e1,e2⟩ := cert
  have k1 := v.cuts b.lo (ind.trans u)
  have k2 := v.cuts b.hi u
  simp only [Trace.cutOK,decide_eq_true_eq] at k1 k2
  have lo := endpoint _ a.edgeDen b.a v.edge_pos (den_pos s n cap npos checks _ (size ▸ k1.1)) e1
  have hi := endpoint _ a.edgeDen b.b v.edge_pos (den_pos s n cap npos checks _ (size ▸ k2.1)) e2
  have dv : (0:ℝ)<a.edgeDen := by exact_mod_cast v.edge_pos
  have mv : (0:ℝ)<a.massDen := by exact_mod_cast v.mass_pos
  have lv : (0:ℝ)<a.multiple := by exact_mod_cast v.multiple_pos
  have ord' : (b.a:ℝ)<b.b := by exact_mod_cast ord
  have sp : (0:ℝ)<AffineRow.scale := by norm_num [AffineRow.scale]
  have len : AffineRow.scale*b.a/a.edgeDen < AffineRow.scale*b.b/a.edgeDen :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ord' sp) dv
  have eq : (b.units:ℝ)*((b.b:ℝ)-b.a) = (b.copies:ℝ)*a.multiple := by
    exact_mod_cast (show (b.units:ℤ)*((b.b:ℤ)-b.a) = b.copies*(a.multiple:ℤ) by
      simpa only [Int.natCast_mul,Int.natCast_sub ord.le] using congrArg (fun x : Nat => (x:Int)) charge)
  have numeric : (b.copies:ℝ)*r.weight*|(AffineRow.scale*b.b/a.edgeDen-AffineRow.scale*b.a/a.edgeDen)⁻¹| =
      a.rate*b.units := by
    rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr len)),AffineRow.weight,← ar.2.1,← ar.2.2.1,Trace.rate]
    have full : AffineRow.scale*b.b/a.edgeDen - AffineRow.scale*b.a/a.edgeDen =
        AffineRow.scale*((b.b:ℝ)-b.a)/a.edgeDen := by ring
    rw [full]
    field_simp [sub_ne_zero.mpr ord'.ne',sp.ne']
    nlinarith only [congrArg (fun z : ℝ => z*a.massNum) eq]
  have wt : 0≤r.weight := by unfold AffineRow.weight; positivity
  have setEq : a.interval s i.val = Ioo (AffineRow.scale*b.a/a.edgeDen) (AffineRow.scale*b.b/a.edgeDen) :=
    congrArg₂ Set.Ioo lo hi
  have measurable : MeasurableSet (a.interval s i.val) := measurableSet_Ioo
  rw [withDensity_indicator measurable,withDensity_const,setEq]
  change b.copies • integerBand r (b.a,b.b) = _
  have ne : b.a ≠ b.b := ord.ne
  simp only [integerBand,ite_eq_right ne,V2Affine.intervalLaw,← ar.2.2.2,
    min_eq_left len.le,max_eq_right len.le]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞,smul_smul,smul_smul]
  apply congrArg (fun z : ℝ≥0∞ => z • volume.restrict _)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) wt),numeric]

theorem group_sum (a : Trace) (s : Sweep) (v : a.Valid s) (r : AffineRow)
    (ar : a.Aligned r) (n : Nat) (cap : Nat→Nat) (size : s.knots=n+1) (npos : 0<n)
    (checks : ∀j<n,rawOK s cap j) :
    ((a.groups.flatMap expandGroup).map (integerBand r)).sum = a.bandMeasure s := by
  rw [Trace.bandMeasure]
  calc
    _ = ∑ i : Fin a.bands,(a.band i.val).copies • integerBand r ((a.band i.val).a,(a.band i.val).b) := by
      have sumCopies (xs : List SlotGroup) :
          (xs.flatMap (fun g => List.replicate g.copies (integerBand r g.ends))).sum =
          (xs.map (fun g => g.copies • integerBand r g.ends)).sum := by
        induction xs with
        | nil => rfl
        | cons g gs ih => simp only [List.flatMap_cons,List.sum_append,List.sum_replicate,List.map_cons,List.sum_cons,ih]
      simp only [Trace.groups,List.map_flatMap,expandGroup,List.map_replicate,integer_ordered]
      rw [sumCopies,List.map_ofFn,Fin.sum_ofFn]
      rfl
    _ = ∑ i : Fin a.bands,volume.withDensity ((a.interval s i.val).indicator
        (fun _ => ENNReal.ofReal (a.rate*(a.band i.val).units))) := by
      exact sum_congr rfl fun i _ => exact_group a s v r ar n cap size npos checks i
    _ = _ := sum_density _ _ (fun i => measurable_const.indicator measurableSet_Ioo)

theorem aligned_row_measure (r : AffineRow) (ok : r.valid) (masks : List Nat)
    (spectrum : (∑ C ∈ Mesh.cycles r.graph,r.law.map (lengthOn C)) =
      (masks.map (fun w => r.band (decode r.edges w))).sum) (a : Trace) (s : Sweep)
    (v : a.Valid s) (ar : a.Aligned r) (n : Nat) (cap : Nat→Nat) (size : s.knots=n+1)
    (npos : 0<n) (checks : ∀j<n,rawOK s cap j)
    (groups : (masks.map (fun w => orderedPair (endpointPair r w))).Perm (a.groups.flatMap expandGroup)) :
    ∑ C ∈ Mesh.cycles r.graph,r.law.map (lengthOn C) = a.bandMeasure s := by
  rw [spectrum,← group_sum a s v r ar n cap size npos checks]
  have perm := (groups.map (integerBand r)).sum_eq
  simp only [List.map_map,Function.comp_def,integer_ordered] at perm
  rw [← perm]
  exact congrArg List.sum (List.map_congr_left (fun w _ =>
    (band_integer r ok w).trans (congrArg (integerBand r) (endpointPair_eq r w).symm)))

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
