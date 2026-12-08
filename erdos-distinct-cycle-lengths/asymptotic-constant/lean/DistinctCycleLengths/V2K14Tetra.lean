module
public import DistinctCycleLengths.V2K14Mixture

/-! A rational witness for a tetrahedron row with seven prescribed
uniform marginals. The witness uses three ordinary affine edge metrics. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Tetra
open Finset MeasureTheory MetricFamily Set
open scoped ENNReal

structure Row where
  sourceIndex : ℕ
  mass : ℚ
  lo : Vector ℕ 7
  hi : Vector ℕ 7
  a : Vector ℚ 6
  b : Vector ℚ 6
  c : Vector ℚ 6
  ab : ℚ
  bc : ℚ
  ca : ℚ

def cycleAt (i : Fin 7) : Finset (Fin 6) := cycles[i.val]'(by exact i.isLt)
def value (v : Vector ℚ 6) (s : Finset (Fin 6)) : ℚ := ∑ e ∈ s, v[e]

def Row.marginals (r : Row) : Bool := decide (∀ i : Fin 7,
  Mixture.cert (value r.a (cycleAt i)) (value r.b (cycleAt i)) (value r.c (cycleAt i))
    r.ab r.bc r.ca r.lo[i] r.hi[i] r.mass = true)
def Row.valid (r : Row) : Bool :=
  r.marginals && r.a.toList.all (0 < ·) && r.b.toList.all (0 < ·) && r.c.toList.all (0 < ·) &&
    decide (0 < r.mass ∧ 0 < r.ab ∧ 0 < r.bc ∧ 0 < r.ca ∧ r.ab + r.bc + r.ca = r.mass)

def Row.cost (r : Row) : ℚ :=
  (r.ab*(value r.a univ + value r.b univ) + r.bc*(value r.b univ + value r.c univ) +
    r.ca*(value r.c univ + value r.a univ))/2

def Row.prescribedCost (r : Row) : ℚ :=
  r.mass * (∑ i : Fin 4, ((r.lo[i.val] + r.hi[i.val] : ℕ):ℚ))/4

noncomputable section
def metricEnds (v : Vector ℚ 6) (e : Fin 6) := tick*(v[e] : ℝ)
def edgeLaw (m : ℚ) (v w : Vector ℚ 6) := V2Affine.law (m : ℝ) (metricEnds v) (metricEnds w)
def Row.law (r : Row) := edgeLaw r.ab r.a r.b + edgeLaw r.bc r.b r.c + edgeLaw r.ca r.c r.a

theorem length_metricEnds (v : Vector ℚ 6) (s : Finset (Fin 6)) :
    lengthOn s (metricEnds v) = tick*(value v s : ℝ) := by simp [metricEnds, value, lengthOn, mul_sum]

private theorem distinct_knots {a b c r s t l h m : ℚ} (ok : Mixture.cert a b c r s t l h m = true) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  simp only [Mixture.cert, Bool.or_eq_true, Mixture.sorted] at ok
  rcases ok with (((((q|q)|q)|q)|q)|q) <;> grind

private theorem segment_measure (m : ℚ) (v w : Vector ℚ 6) (s : Finset (Fin 6)) (ne : value v s ≠ value w s) :
    (edgeLaw m v w).map (lengthOn s) = Mixture.band m (value v s) (value w s) := by
  have nne : lengthOn s (metricEnds v) ≠ lengthOn s (metricEnds w) := by
    rw [length_metricEnds, length_metricEnds]
    exact mul_right_injective₀ (by norm_num [tick] : tick ≠ 0) |>.ne (by exact_mod_cast ne)
  rw [edgeLaw, V2Affine.cycle_marginal _ _ _ _ nne, length_metricEnds, length_metricEnds, Mixture.band]

theorem prescribed_marginal (r : Row) (ok : r.marginals = true) (i : Fin 7) :
    r.law.map (lengthOn (cycleAt i)) = Mixture.band r.mass r.lo[i] r.hi[i] := by
  have spec := of_decide_eq_true ok i
  obtain ⟨ab,bc,ca⟩ := distinct_knots spec
  rw [Row.law, Measure.map_add _ _ (measurable_lengthOn _), Measure.map_add _ _ (measurable_lengthOn _),
    segment_measure _ _ _ _ ab, segment_measure _ _ _ _ bc, segment_measure _ _ _ _ ca]
  exact Mixture.cert_sound spec

theorem all_cycles : (List.ofFn cycleAt).toFinset = Mesh.cycles graph := by rw [graph_cycles]; decide

theorem law_mass (r : Row) (ok : r.valid = true) : r.law Set.univ = ENNReal.ofReal (r.mass : ℝ) := by
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_,ab,bc,ca,wt⟩ := ok.2
  rw [← wt]
  push_cast
  simp only [Row.law, Measure.add_apply, edgeLaw, V2Affine.law_mass]
  rw [ENNReal.ofReal_add (by exact_mod_cast add_nonneg ab.le bc.le) (by exact_mod_cast ca.le),
    ENNReal.ofReal_add (by exact_mod_cast ab.le) (by exact_mod_cast bc.le)]

private theorem ends_positive (v : Vector ℚ 6) (pos : v.toList.all (0 < ·) = true) (e : Fin 6) :
    0 < metricEnds v e := by
  apply mul_pos (by norm_num [tick] : 0 < tick)
  have h : 0 < v[e] := of_decide_eq_true (List.all_eq_true.mp pos v[e] (by simp))
  exact_mod_cast h

instance segment_finite (m : ℚ) (v w : Vector ℚ 6) : IsFiniteMeasure (edgeLaw m v w) :=
  @Measure.smul_finite _ _ _ (Measure.isFiniteMeasure_map V2Affine.unitLaw _) _ ENNReal.ofReal_ne_top

theorem admissible (r : Row) (ok : r.valid = true) :
    IsFiniteMeasure r.law ∧ (∀ᵐ v ∂r.law, ∀ e, 0 < v e) ∧ Integrable (lengthOn univ) r.law := by
  simp only [Row.valid, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,_⟩ := ok
  unfold Row.law
  have each (m : ℚ) (v w : Vector ℚ 6) (hv : v.toList.all (0 < ·) = true) (hw : w.toList.all (0 < ·) = true) :
      ∀ᵐ z ∂edgeLaw m v w, ∀ e, 0 < z e :=
    V2Affine.law_positive _ _ _ (ends_positive v hv) (ends_positive w hw)
  exact ⟨inferInstance, (ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨each _ _ _ a b, each _ _ _ b c⟩,
    each _ _ _ c a⟩), ((V2Affine.law_integrable ..).add_measure (V2Affine.law_integrable ..)).add_measure
      (V2Affine.law_integrable ..)⟩

private theorem edge_mean (m : ℚ) (v w : Vector ℚ 6) (pos : 0 ≤ m) :
    (∫ x, lengthOn univ x ∂edgeLaw m v w) = (m:ℝ)*(tick*value v univ + tick*value w univ)/2 := by
  rw [edgeLaw, V2Affine.mean_cost _ (by exact_mod_cast pos), length_metricEnds, length_metricEnds]

theorem mean_cost (r : Row) (ok : r.valid = true) : (∫ x, lengthOn univ x ∂r.law) = tick*r.cost := by
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  have a : Integrable (lengthOn univ) (edgeLaw r.ab r.a r.b) := V2Affine.law_integrable ..
  have b : Integrable (lengthOn univ) (edgeLaw r.bc r.b r.c) := V2Affine.law_integrable ..
  have c : Integrable (lengthOn univ) (edgeLaw r.ca r.c r.a) := V2Affine.law_integrable ..
  obtain ⟨_,ab,bc,ca,_⟩ := ok.2
  rw [Row.law, integral_add_measure (a.add_measure b) c, integral_add_measure a b,
    edge_mean _ _ _ ab.le, edge_mean _ _ _ bc.le, edge_mean _ _ _ ca.le]
  unfold Row.cost
  push_cast
  ring

end
end DistinctCycleLengths.V2K14.Tetra
