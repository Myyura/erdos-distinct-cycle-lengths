module
public import DistinctCycleLengths.V2K14GirthBounds
public import DistinctCycleLengths.CurrentCompletion
public import DistinctCycleLengths.V2K14WindowBounds

/-! A physical cycle uses at most as many edges as the graph has vertices.
The smaller of the total endpoint length and the vertex-count bound controls
the support even on rows with more than 48 unscaled units of total length. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Window
open Mesh Mesh.Subdivision Mesh.EarCount V2K14Fixed V2Completion MetricFamily
open MeasureTheory Finset Set

private theorem endpoint_sum (r : AffineRow) (f : ℕ × ℕ → ℕ)
    (ok : endpointOK r f = true) (C : Finset (Fin r.edges)) (hc : C ∈ Mesh.cycles r.graph) :
    320*(∑ e ∈ C, f r.weights[e.val]) ≤ 15365*r.edgeDen := by
  have len : C.card ≤ r.vertices := (minimal_card_le_support (cycle_minimal
    ((mem_cycles_iff ..).mp hc))).trans (by simpa using card_le_univ (support r.graph C))
  simp only [endpointOK,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  rcases ok with total|each
  · have all : (∑ e : Fin r.edges, f r.weights[e.val]) = (r.weights.map f).sum := by
      rw [← Fin.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map r.weights f)
    exact (Nat.mul_le_mul_left 320 (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))).trans
      (by simpa only [all] using total)
  · let b := 15365*r.edgeDen/(320*r.vertices)
    have per (e : Fin r.edges) : f r.weights[e.val] ≤ b := by
      exact each _ (List.mem_map.mpr ⟨r.weights[e.val],List.getElem_mem ..,rfl⟩)
    have bound : (∑ e ∈ C, f r.weights[e.val]) ≤ C.card*b := by
      simpa using sum_le_sum (s := C) (fun e _ => per e)
    calc
      _ ≤ 320*(r.vertices*b) := Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ len))
      _ = b*(320*r.vertices) := by ring
      _ ≤ _ := Nat.div_mul_le_self ..

theorem endpoint_mem (r : AffineRow) (f : ℕ × ℕ → ℕ) (ok : endpointOK r f = true)
    (den : 0 < r.edgeDen) (C : Finset (Fin r.edges)) (hc : C ∈ Mesh.cycles r.graph) :
    lengthOn C (fun e => AffineRow.scale*(f r.weights[e.val]:ℝ)/r.edgeDen) ∈ Icc 0 maxLength := by
  have sum := endpoint_sum r f ok C hc
  have real : 320*(∑ e ∈ C, (f r.weights[e.val]:ℝ)) ≤ 15365*(r.edgeDen:ℝ) := by exact_mod_cast sum
  unfold lengthOn
  rw [← sum_div,←mul_sum]
  constructor
  · unfold AffineRow.scale; positivity
  · apply (div_le_iff₀ (by exact_mod_cast den : 0 < (r.edgeDen:ℝ))).mpr
    unfold maxLength AffineRow.scale
    linarith only [real]

theorem interval_supported (w a b : ℝ) (ha : a ∈ Icc 0 maxLength)
    (hb : b ∈ Icc 0 maxLength) :
    V2Affine.intervalLaw w a b (Icc 0 maxLength)ᶜ = 0 := by
  have empty : (Icc 0 maxLength)ᶜ ∩ Ioo (min a b) (max a b) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 ⟨(le_min ha.1 hb.1).trans hx.2.1.le,hx.2.2.le.trans (max_le ha.2 hb.2)⟩
  simp only [V2Affine.intervalLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Icc.compl,
    empty,measure_empty,smul_zero]

private theorem affine_cycle_supported (r : AffineRow) (ok : rowOK r = true)
    (hv : r.valid = true) (C : Finset (Fin r.edges)) (hC : C ∈ Mesh.cycles r.graph) :
    r.law.map (lengthOn C) (Icc 0 maxLength)ᶜ = 0 := by
  simp only [AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  simp only [rowOK,Bool.and_eq_true] at ok
  have a := endpoint_mem r Prod.fst ok.1 hv.1.2.1 C hC
  have b := endpoint_mem r Prod.snd ok.2 hv.1.2.1 C hC
  rw [r.cycle_law,AffineRow.band]
  split_ifs
  · have outside : lengthOn C r.start ∉ (Icc 0 maxLength)ᶜ := by exact fun f => f a
    simp only [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Icc.compl,indicator_of_notMem outside,smul_zero]
  · exact interval_supported _ _ _ a b
theorem affine_family_supported (rs : List AffineRow) (h : rs.all rowOK = true)
    (valid : rs.all AffineRow.valid = true) :
    (family rs).cycleMeasure (Icc 0 maxLength)ᶜ = 0 := by
  unfold cycleMeasure
  rw [Measure.finsetSum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Measure.finsetSum_apply]
  exact sum_eq_zero fun C hC => affine_cycle_supported rs[i] (List.all_eq_true.mp h _ (List.getElem_mem ..))
    (List.all_eq_true.mp valid _ (List.getElem_mem ..)) C hC


end DistinctCycleLengths.V2K14.Window
