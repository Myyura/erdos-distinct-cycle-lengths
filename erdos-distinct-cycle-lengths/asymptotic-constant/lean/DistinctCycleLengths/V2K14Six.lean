module
public import DistinctCycleLengths.V2K14SixShard0
public import DistinctCycleLengths.V2K14SixShard1
public import DistinctCycleLengths.V2K14SixShard2
public import DistinctCycleLengths.V2K14SixShard3

/-! The complete six-edge affine subfamily of the K14 moving data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open Certificate Finset MeasureTheory MetricFamily Set
open scoped ENNReal

set_option maxRecDepth 2000 in
theorem row_count : rows.length = 316 := by decide

private theorem all_valid : rows.all SixRow.valid = true := by
  simp [rows, valid0, valid1, valid2, valid3]

theorem row_valid (r : SixRow) (hr : r ∈ rows) : r.valid = true :=
  List.all_eq_true.mp all_valid r hr

set_option maxRecDepth 10000 in
theorem source_indices_distinct : (rows.map SixRow.sourceIndex).Nodup := by
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.isChain_iff_pairwise.mp
  decide

set_option maxRecDepth 3000 in
theorem mass_numerator : (rows.map SixRow.mass).sum = 6265067040774448919864 := by
  simp [rows, mass0, mass1, mass2, mass3]

set_option maxRecDepth 3000 in
theorem cost_numerator : (rows.map SixRow.costNum).sum = 24858558245226674504877833 := by
  simp [rows, cost0, cost1, cost2, cost3]

noncomputable section
def family (rs : List SixRow) : MetricFamily (Fin rs.length) where
  edges _ := 6
  vertices _ := 4
  graph _ := graph
  law i := rs[i].law

abbrev packing := family rows

private theorem admissible_of_valid (rs : List SixRow) (valid : ∀ r ∈ rs, r.valid = true) :
    (family rs).Admissible := by
  intro i
  let r := rs[i]
  have h := valid r (List.getElem_mem ..)
  simp only [SixRow.valid, Bool.and_eq_true] at h
  exact ⟨@Measure.smul_finite _ _ _ (Measure.isFiniteMeasure_map V2Affine.unitLaw
    (V2Affine.metric (ends r.start) (ends r.finish))) _ ENNReal.ofReal_ne_top,
    template_connected Shape.tetrahedron, V2Affine.law_positive r.weight _ _
    (positive_ends h.1.1.2) (positive_ends h.1.2), V2Affine.law_integrable ..⟩

theorem admissible : packing.Admissible := admissible_of_valid rows row_valid

private theorem row_sum {A : Type*} [AddCommMonoid A] (rs : List SixRow) (f : SixRow → A) :
    (∑ i : Fin rs.length, f rs[i]) = (rs.map f).sum := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map rs f)

private theorem family_cycles (rs : List SixRow) (valid : ∀ r ∈ rs, r.valid = true) :
    (family rs).cycleMeasure = (rs.map (fun r => (cycles.map r.band).sum)).sum := by
  change (∑ i : Fin rs.length, ∑ c ∈ Mesh.cycles graph, rs[i].law.map (lengthOn c)) = _
  rw [← row_sum rs (fun r => (cycles.map r.band).sum)]
  apply sum_congr rfl
  intro i _
  exact row_measure rs[i] (valid _ (List.getElem_mem ..))

theorem cycle_measure : packing.cycleMeasure = (rows.map (fun r => (cycles.map r.band).sum)).sum :=
  family_cycles rows row_valid

private theorem sum_scale (rs : List SixRow) (f : SixRow → ℝ) (g : SixRow → ℕ) (c : ℝ)
    (h : ∀ r, f r = c*(g r : ℝ)) : (rs.map f).sum = c*((rs.map g).sum : ℝ) := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, h, ih]

private theorem family_rank (rs : List SixRow) :
    (family rs).integratedRank = 3/(Q:ℝ)*((rs.map SixRow.mass).sum:ℝ) := by
  change (∑ i : Fin rs.length, (3:ℝ)*rs[i].law.real Set.univ) = _
  rw [row_sum rs (fun r => 3*r.law.real Set.univ)]
  exact sum_scale _ _ _ _ (fun r => by rw [row_rank]; push_cast; ring)

private theorem family_cost (rs : List SixRow) :
    (family rs).integratedCost = tick/(2*Q)*((rs.map SixRow.costNum).sum:ℝ) := by
  change (∑ i : Fin rs.length, ∫ x, lengthOn univ x ∂rs[i].law) = _
  rw [row_sum rs (fun r => ∫ x, lengthOn univ x ∂r.law)]
  exact sum_scale _ _ _ _ (fun r => by rw [row_cost]; ring)

theorem integrated_rank : packing.integratedRank = 2349400140290418344949 / 12500000000000000000000 := by
  rw [family_rank, mass_numerator]
  norm_num [Q]

theorem integrated_cost :
    packing.integratedCost = 828361736405688474526044029059 / 3200000000000000000000000000000 := by
  rw [family_cost, cost_numerator]
  norm_num [tick, Q]

end
end DistinctCycleLengths.V2K14
