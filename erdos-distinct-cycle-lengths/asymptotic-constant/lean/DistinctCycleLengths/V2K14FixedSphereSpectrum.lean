module
public import DistinctCycleLengths.V2K14SphereDensity
public import DistinctCycleLengths.V2K14FixedSpheres

/-! Complete scalar laws of the circles in every isotropic fixed row. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset MeasureTheory MetricFamily

theorem sphere_dimensions : sphereRows.all (fun r => decide (r.dim = 3 ∨ r.dim = 5)) = true := by decide +kernel

noncomputable def SphereRow.kernel (r : SphereRow) : ℝ → ℝ :=
  if r.dim = 3 then Sphere.densityThree else Sphere.densityFive

theorem fixed_sphere_cycle (i : Fin sphereRows.length) (C : Finset (Fin sphereRows[i].base.edges)) :
    (sphereRows[i].law).map (lengthOn C) = sphereRows[i].cycleImage C sphereRows[i].kernel := by
  have h : sphereRows[i].dim = 3 ∨ sphereRows[i].dim = 5 :=
    of_decide_eq_true <| List.all_eq_true.mp sphere_dimensions _ (List.getElem_mem ..)
  rcases h with h|h
  · rw [SphereRow.kernel,ite_eq_left h]
    exact sphereRows[i].cycle_density_three h C
  · rw [SphereRow.kernel,ite_eq_right (by omega)]
    exact sphereRows[i].cycle_density_five h C

theorem fixed_sphere_spectrum : (sphereFamily sphereRows).cycleMeasure =
    ∑ i : Fin sphereRows.length, ∑ C ∈ Mesh.cycles sphereRows[i].base.graph,
      sphereRows[i].cycleImage C sphereRows[i].kernel := by
  unfold MetricFamily.cycleMeasure
  exact sum_congr rfl fun i _ => sum_congr rfl fun C _ => fixed_sphere_cycle i C

end DistinctCycleLengths.V2K14Fixed
