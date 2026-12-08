module
public import DistinctCycleLengths.V2K14Mixture

/-! Three rational line segments in one graph's edge-length space.
A finite certificate identifies the uniform law of each actual cycle. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Prescribed
open Finset MeasureTheory MetricFamily Set
open scoped ENNReal Classical

structure Row (m n : ℕ) where
  graph : Mesh.Edges m n
  a : Vector ℚ m
  b : Vector ℚ m
  c : Vector ℚ m
  ab : ℚ
  bc : ℚ
  ca : ℚ

variable {m n : ℕ}

def Row.mass (r : Row m n) := r.ab + r.bc + r.ca
def total (v : Vector ℚ m) (s : Finset (Fin m)) := ∑ e ∈ s, v[e]
def Row.cost (r : Row m n) : ℚ :=
  (r.ab*(total r.a univ + total r.b univ) + r.bc*(total r.b univ + total r.c univ) +
    r.ca*(total r.c univ + total r.a univ))/2

def Row.valid (r : Row m n) : Bool :=
  r.a.toList.all (0 < ·) && r.b.toList.all (0 < ·) && r.c.toList.all (0 < ·) &&
    decide (0 ≤ r.ab ∧ 0 ≤ r.bc ∧ 0 ≤ r.ca)

def Row.cert (r : Row m n) (s : Finset (Fin m)) (lo hi : ℚ) : Bool :=
  Mixture.cert (total r.a s) (total r.b s) (total r.c s) r.ab r.bc r.ca lo hi r.mass

noncomputable section

def ends (v : Vector ℚ m) (e : Fin m) := tick*(v[e] : ℝ)
def segment (w : ℚ) (v v' : Vector ℚ m) := V2Affine.law (w:ℝ) (ends v) (ends v')
def Row.law (r : Row m n) := segment r.ab r.a r.b + segment r.bc r.b r.c + segment r.ca r.c r.a

theorem length_ends (s : Finset (Fin m)) (v : Vector ℚ m) :
    lengthOn s (ends v) = tick*(total v s : ℝ) := by
  simp [lengthOn,ends,total,mul_sum]

theorem segment_map (w : ℚ) {v v' : Vector ℚ m} {s : Finset (Fin m)} (h : total v s ≠ total v' s) :
    (segment w v v').map (lengthOn s) = Mixture.band w (total v s) (total v' s) := by
  have ne : lengthOn s (ends v) ≠ lengthOn s (ends v') := by
    rw [length_ends,length_ends]
    exact (mul_right_injective₀ (by norm_num [tick] : tick ≠ 0)).ne (by exact_mod_cast h)
  rw [segment,V2Affine.cycle_marginal _ _ _ _ ne,length_ends,length_ends,Mixture.band]

theorem cycle_law (r : Row m n) {s : Finset (Fin m)} {lo hi : ℚ} (h : r.cert s lo hi = true) :
    r.law.map (lengthOn s) = Mixture.band r.mass lo hi := by
  have neq : total r.a s ≠ total r.b s ∧ total r.b s ≠ total r.c s ∧ total r.c s ≠ total r.a s := by
    simp only [Row.cert,Mixture.cert,Bool.or_eq_true,Mixture.sorted] at h
    rcases h with (((((q|q)|q)|q)|q)|q) <;> grind
  rw [Row.law,Measure.map_add _ _ (measurable_lengthOn _),Measure.map_add _ _ (measurable_lengthOn _),
    segment_map _ neq.1,segment_map _ neq.2.1,segment_map _ neq.2.2]
  exact Mixture.cert_sound h

instance segment_finite (w : ℚ) (v v' : Vector ℚ m) : IsFiniteMeasure (segment w v v') :=
  @Measure.smul_finite _ _ _ (Measure.isFiniteMeasure_map V2Affine.unitLaw _) _ ENNReal.ofReal_ne_top

theorem mass_eq (r : Row m n) (ok : r.valid = true) : r.law.real Set.univ = (r.mass:ℝ) := by
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ab,bc,ca⟩ := ok.2
  simp only [Row.law,segment,Measure.real,Measure.add_apply,V2Affine.law_mass]
  rw [← ENNReal.ofReal_add (by exact_mod_cast ab) (by exact_mod_cast bc),
    ← ENNReal.ofReal_add (by exact_mod_cast add_nonneg ab bc) (by exact_mod_cast ca),
    ENNReal.toReal_ofReal (by exact_mod_cast add_nonneg (add_nonneg ab bc) ca)]
  simp [Row.mass]

theorem mean_cost (r : Row m n) (ok : r.valid = true) : (∫ x, lengthOn univ x ∂r.law) = tick*r.cost := by
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ab,bc,ca⟩ := ok.2
  have edge (w : ℚ) (hw : 0 ≤ w) (v v' : Vector ℚ m) :
      (∫ x, lengthOn univ x ∂segment w v v') = (w:ℝ)*(tick*total v univ + tick*total v' univ)/2 := by
    rw [segment,V2Affine.mean_cost _ (by exact_mod_cast hw),length_ends,length_ends]
  have ia : Integrable (lengthOn univ) (segment r.ab r.a r.b) := V2Affine.law_integrable ..
  have ib : Integrable (lengthOn univ) (segment r.bc r.b r.c) := V2Affine.law_integrable ..
  have ic : Integrable (lengthOn univ) (segment r.ca r.c r.a) := V2Affine.law_integrable ..
  rw [Row.law,integral_add_measure (ia.add_measure ib) ic,integral_add_measure ia ib,edge _ ab,edge _ bc,edge _ ca]
  unfold Row.cost
  push_cast
  ring

theorem admissible (r : Row m n) (ok : r.valid = true) :
    IsFiniteMeasure r.law ∧ (∀ᵐ x ∂r.law, ∀ e, 0 < x e) ∧ Integrable (lengthOn univ) r.law := by
  simp only [Row.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,_⟩ := ok
  have pos (v : Vector ℚ m) (h : v.toList.all (0 < ·) = true) (e : Fin m) : 0 < ends v e := by
    have hi : 0 < v[e] := of_decide_eq_true (List.all_eq_true.mp h v[e] (by simp))
    exact mul_pos (by norm_num [tick]) (by exact_mod_cast hi)
  simp only [Row.law]
  exact ⟨inferInstance,ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨
    V2Affine.law_positive _ _ _ (pos _ a) (pos _ b),V2Affine.law_positive _ _ _ (pos _ b) (pos _ c)⟩,
    V2Affine.law_positive _ _ _ (pos _ c) (pos _ a)⟩,
    ((V2Affine.law_integrable ..).add_measure (V2Affine.law_integrable ..)).add_measure (V2Affine.law_integrable ..)⟩

end
end DistinctCycleLengths.V2K14.Prescribed
