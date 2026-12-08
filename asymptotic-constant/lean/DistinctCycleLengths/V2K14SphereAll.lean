module
public import DistinctCycleLengths.V2K14SphereGrid
public import DistinctCycleLengths.V2K14SphereNonzero00
public import DistinctCycleLengths.V2K14SphereNonzero10
public import DistinctCycleLengths.V2K14SphereNonzero20
public import DistinctCycleLengths.V2K14SphereNonzero21
public import DistinctCycleLengths.V2K14SphereNonzero22
public import DistinctCycleLengths.V2K14SphereNonzero24
public import DistinctCycleLengths.V2K14SphereNonzero25
public import DistinctCycleLengths.V2K14SphereNonzero26

/-! All 34 fixed spherical laws have nondegenerate cycle marginals.
The radius is rounded on the native rational grid of the fixed ledger. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow
open MeasureTheory MetricFamily Finset V2K14Fixed

private def nonzero (r : SphereRow) := ∀ C ∈ Mesh.cycles r.base.graph, 0 < r.shiftSquare C

private theorem prepend {r : SphereRow} {rs : List SphereRow} (one : nonzero r)
    (tail : ∀ s ∈ rs, nonzero s) : ∀ s ∈ r::rs, nonzero s := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl|h
  · exact one
  · exact tail s h

private theorem checked : ∀ r ∈ sphereRows, nonzero r :=
    prepend Data.positive00 (
    prepend Data.positive01 (
    prepend Data.positive02 (
    prepend Data.positive03 (
    prepend Data.positive04 (
    prepend Data.positive05 (
    prepend Data.positive06 (
    prepend Data.positive07 (
    prepend Data.positive08 (
    prepend Data.positive09 (
    prepend Data.positive10 (
    prepend Data.positive11 (
    prepend Data.positive12 (
    prepend Data.positive13 (
    prepend Data.positive14 (
    prepend Data.positive15 (
    prepend Data.positive16 (
    prepend Data.positive17 (
    prepend Data.positive18 (
    prepend Data.positive19 (
    prepend Data.positive20 (
    prepend Data.positive21 (
    prepend Data.positive22 (
    prepend Data.positive23 (
    prepend Data.positive24 (
    prepend Data.positive25 (
    prepend Data.positive26 (
    prepend Data.positive27 (
    prepend Data.positive28 (
    prepend Data.positive29 (
    prepend Data.positive30 (
    prepend Data.positive31 (
    prepend Data.positive32 (
    prepend Data.positive33 (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))))))

theorem all_shift_positive (r : SphereRow) (hr : r ∈ sphereRows) :
    ∀ C ∈ Mesh.cycles r.base.graph, 0 < r.shiftSquare C := checked r hr

/-- The upper radius keeps a rational endpoint exact when the radicand
is a perfect square on this grid. -/
def tightRadius (r : SphereRow) (C : Finset (Fin r.base.edges)) (k : ℕ) : ℚ :=
  if (r.radialFloor C k)^2 = (r.shiftSquare C).toNat*k^2 then r.lowerRadius C k else r.upperRadius C k

theorem fixed_cycle_profile (r : SphereRow) (hr : r ∈ sphereRows)
    (C : Finset (Fin r.base.edges)) (hc : C ∈ Mesh.cycles r.base.graph) (k : ℕ) (hk : 0 < k) :
    r.law.map (lengthOn C) ≤ r.upperProfile C (r.lowerRadius C k) (r.tightRadius C k) := by
  have pos := r.all_shift_positive hr C hc
  have valid := List.all_eq_true.mp sphere_valid r hr
  simp only [SphereRow.valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have den := valid.1.1.2.1
  have dim := of_decide_eq_true (List.all_eq_true.mp sphere_dimensions r hr)
  unfold tightRadius
  split_ifs with eq
  · have cast : ((r.shiftSquare C).toNat:ℤ) = r.shiftSquare C := Int.toNat_of_nonneg pos.le
    have qp : 0 < (r.shiftSquare C).toNat := by omega
    have p : 0 < r.radialFloor C k := Nat.sqrt_pos.mpr (Nat.mul_pos qp (pow_pos hk 2))
    have lp : 0 < r.lowerRadius C k := div_pos (Nat.cast_pos.mpr p) (mul_pos (Nat.cast_pos.mpr den) (Nat.cast_pos.mpr hk))
    have sq : ((r.base.edgeDen:ℚ)*r.lowerRadius C k)^2 = (r.shiftSquare C:ℚ) := by
      have kp : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have dp : (r.base.edgeDen:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr den.ne'
      unfold lowerRadius
      field_simp
      have raw : ((r.radialFloor C k:ℕ):ℚ)^2 = (((r.shiftSquare C).toNat:ℕ):ℚ)*k^2 := by exact_mod_cast eq
      have lift : (((r.shiftSquare C).toNat:ℕ):ℚ) = (r.shiftSquare C:ℚ) := by exact_mod_cast cast
      rw [lift] at raw
      exact raw.trans (mul_comm ..)
    exact r.cycle_le_rational_profile C dim den lp lp.le sq.le sq.ge
  · exact r.rounded_cycle_profile C dim den pos k hk

noncomputable def layerUpper (rs : List SphereRow) (p : SphereRow → ℕ) : Measure ℝ :=
  ∑ i : Fin rs.length, ∑ C ∈ Mesh.cycles rs[i].base.graph,
    rs[i].upperProfile C (rs[i].lowerRadius C (p rs[i])) (rs[i].tightRadius C (p rs[i]))

private theorem sum_profiles (rs : List SphereRow) (p : SphereRow → ℕ)
    (rows : ∀ r ∈ rs, ∀ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C) ≤
      r.upperProfile C (r.lowerRadius C (p r)) (r.tightRadius C (p r))) :
    (sphereFamily rs).cycleMeasure ≤ layerUpper rs p := by
  unfold cycleMeasure layerUpper
  exact sum_le_sum fun i _ => sum_le_sum fun C hC => rows _ (List.getElem_mem ..) _ hC

theorem spherical_layer_profile (precision : SphereRow → ℕ) (hp : ∀ r ∈ sphereRows, 0 < precision r) :
    (sphereFamily sphereRows).cycleMeasure ≤ layerUpper sphereRows precision :=
  sum_profiles sphereRows precision fun r hr C hc => r.fixed_cycle_profile hr C hc _ (hp _ hr)

/-- The envelope at the precision of each verified source row. -/
theorem spherical_ledger_profile :
    (sphereFamily sphereRows).cycleMeasure ≤ layerUpper sphereRows ledgerPrecision :=
  spherical_layer_profile ledgerPrecision fun r hr =>
    (of_decide_eq_true (List.all_eq_true.mp ledger_denominators r hr)).1

end DistinctCycleLengths.V2K14Fixed.SphereRow
