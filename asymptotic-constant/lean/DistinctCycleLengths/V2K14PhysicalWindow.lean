module
public import DistinctCycleLengths.V2K14ChartWindowData
public import DistinctCycleLengths.V2K14AffineWindow
public import DistinctCycleLengths.CurrentPhysicalCells

/-! All 4,119 physical graph laws are supported on the certified window.
Consequently the four-decimal lower bound requires only local density
comparisons on the finite partition. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Window
open V2K14Fixed V2Completion MetricFamily MeasureTheory Set Finset

private theorem special_family {R : Type} (rs : List R) (base : R → AffineRow)
    (μ : (r : R) → Measure (Fin (base r).edges → ℝ))
    (each : ∀ r ∈ rs, WindowRows (base r) (μ r)) :
    (∑ i : Fin rs.length, ∑ C ∈ Mesh.cycles (base rs[i]).graph, (μ rs[i]).map (lengthOn C))
      (Icc 0 maxLength)ᶜ = 0 := by
  rw [Measure.finsetSum_apply]
  exact sum_eq_zero fun i _ => each _ (List.getElem_mem _)

private theorem sphere_window (rs : List SphereRow) (ok : rs.all SphereRow.valid = true)
    (chk : rs.all sphereCheck = true) : (sphereFamily rs).cycleMeasure (Icc 0 maxLength)ᶜ = 0 :=
  special_family rs SphereRow.base SphereRow.law fun r hr =>
    sphere_row r (List.all_eq_true.mp ok r hr) (List.all_eq_true.mp chk r hr) _

private theorem product_window (rs : List ProductRow) (ok : rs.all ProductRow.valid = true)
    (chk : rs.all (fun r => endpointOK r.base twiceCenter) = true) : (productFamily rs).cycleMeasure (Icc 0 maxLength)ᶜ = 0 :=
  special_family rs ProductRow.base ProductRow.law fun r hr =>
    product_row r (List.all_eq_true.mp ok r hr) (List.all_eq_true.mp chk r hr)

private theorem simplex_window (rs : List SimplexRow) (ok : rs.all SimplexRow.valid = true)
    (chk : rs.all simplexCheck = true) : (simplexFamily rs).cycleMeasure (Icc 0 maxLength)ᶜ = 0 :=
  special_family rs SimplexRow.base SimplexRow.law fun r hr =>
    simplex_row r (List.all_eq_true.mp ok r hr) (List.all_eq_true.mp chk r hr)

private theorem one_window {n m} (G : Mesh.Edges m n) (μ : Measure (Fin m → ℝ))
    (h : (∑ C ∈ Mesh.cycles G, μ.map (lengthOn C)) (Icc 0 maxLength)ᶜ = 0) :
    (one G μ).cycleMeasure (Icc 0 maxLength)ᶜ = 0 := by
  have e : (one G μ).cycleMeasure = ∑ C ∈ Mesh.cycles G, μ.map (lengthOn C) := Fintype.sum_unique _
  rw [e,h]

private theorem tilted_window (t : TiltedRow) (ok : t.valid = true) (chk : sphereCheck t.sphere = true) :
    (one t.base.graph t.law).cycleMeasure (Icc 0 maxLength)ᶜ = 0 := by
  apply one_window
  simp only [TiltedRow.valid,Bool.and_eq_true] at ok
  exact sphere_row t.sphere ok.1 chk _

private theorem prescribed_window {m n : ℕ} (r : Prescribed.Row m n) (bs : List (Finset (Fin m) × ℚ × ℚ))
    (complete : Mesh.cycles r.graph = (bs.map Prod.fst).toFinset)
    (marginal : ∀ p ∈ bs, r.law.map (lengthOn p.1) = Mixture.band r.mass p.2.1 p.2.2)
    (checked : bs.all (fun p => decide ((0 ≤ p.2.1 ∧ p.2.1 ≤ 15365) ∧ (0 ≤ p.2.2 ∧ p.2.2 ≤ 15365)))) :
    (one r.graph r.law).cycleMeasure (Icc 0 maxLength)ᶜ = 0 := by
  apply one_window
  rw [Measure.finsetSum_apply]
  refine sum_eq_zero fun C hC => ?_
  rw [complete,List.mem_toFinset,List.mem_map] at hC
  obtain ⟨p,hp,rfl⟩ := hC
  have bounds := of_decide_eq_true (List.all_eq_true.mp checked p hp)
  rw [marginal p hp]
  exact band_window _ _ _ bounds.1 bounds.2

private theorem fixed_window_mass : fixedFamily.cycleMeasure (Icc 0 maxLength)ᶜ = 0 := by
  have k := prescribed_window _ _ Prescribed.k33_all_cycles (fun _ hp => Prescribed.k33_spectrum hp) (by decide +kernel)
  have t := prescribed_window _ _ Prescribed.tetra_all_cycles (fun _ hp => Prescribed.tetra_spectrum hp) (by decide +kernel)
  simp only [fixedFamily,merge_cycleMeasure,Measure.add_apply,fixed_affine_window,
    sphere_window sphereRows sphere_valid sphere_data, simplex_window simplexRows simplex_valid simplex_data,
    product_window productRows product_valid product_data,k,t,tilted_window tiltedRow tilted_valid tilted_data,add_zero]

private theorem supported (μ : Measure ℝ) (h : μ (Icc 0 maxLength)ᶜ = 0) :
    ∀ᵐ t ∂μ, t ∈ Icc 0 maxLength := ae_iff.mpr h

theorem fixed_window : ∀ᵐ t ∂fixedFamily.cycleMeasure, t ∈ Icc 0 maxLength :=
  supported fixedFamily.cycleMeasure fixed_window_mass

theorem physical_window : ∀ᵐ t ∂physical.cycleMeasure, t ∈ Icc 0 maxLength := by
  rw [physical_cycle_measure,ae_add_measure_iff]
  exact ⟨fixed_window,moving_window⟩

theorem coefficient_gt_15752_of_cell_densities
    (fixed : ∀ i : Ledger.CellIndex, fixedFamily.cycleMeasure.restrict (Ledger.gridCell i) ≤
      Ledger.fixedCharge i • volume.restrict (Ledger.gridCell i))
    (moving : ∀ i : Ledger.CellIndex, V2K14Moving.packing.cycleMeasure.restrict (Ledger.gridCell i) ≤
      Ledger.movingCharge i • volume.restrict (Ledger.gridCell i)) :
    (1.5752:ℝ) < sharpCoefficient :=
  Ledger.coefficient_gt_15752_of_cells ⟨fixed_window,fixed⟩ ⟨moving_window,moving⟩

end DistinctCycleLengths.V2K14.Window
