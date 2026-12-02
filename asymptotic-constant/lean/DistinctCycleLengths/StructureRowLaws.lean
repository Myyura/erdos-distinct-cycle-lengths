module
public import DistinctCycleLengths.StructureRowOpening

/-! Borel laws produced from one original row by an opening. The cycle
inequality follows from the actual length-preserving injection, including
when different input cycles have the same metric length. -/
@[expose] public section
namespace DistinctCycleLengths.Structure.RowOpening
open Finset Filter MeasureTheory MetricFamily Mesh Exhaustion Stations
open scoped Classical Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} {G : Edges m n} (s : RowOpening G) (μ : Measure (Fin m→ℝ))

def model : MetricFamily (Fin s.rows) where
  edges := s.edges
  vertices := s.verts
  graph := s.graph
  law i := μ.map (s.lengths i)
variable [IsFiniteMeasure μ] (pos : ∀ᵐ x ∂μ,∀ e,0<x e) (ci : Integrable (lengthOn univ) μ)

include pos ci in
omit [IsFiniteMeasure μ] in
theorem row_integrable (i) : Integrable (fun x => lengthOn univ (s.lengths i x)) μ := by
  apply ci.mono' ((measurable_lengthOn univ).comp (s.measurable_lengths i)).aestronglyMeasurable
  filter_upwards [pos] with x hx
  have nn (t) : 0≤lengthOn univ (s.lengths t x) := sum_nonneg fun e _ => (s.positive_lengths _ hx e).le
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (nn i)]
  exact (single_le_sum (fun z _ => nn z) (mem_univ i)).trans (s.total_length x (fun e => (hx e).le))

include pos ci in
theorem admissible : (s.model μ).Admissible := by
  intro i
  refine ⟨Measure.isFiniteMeasure_map μ _,s.connected i,?_,?_⟩
  · change ∀ᵐ x ∂μ.map (s.lengths i),∀ e,0<x e
    apply (ae_map_iff (s.measurable_lengths i).aemeasurable ?_).mpr
    · exact pos.mono fun _ hx => s.positive_lengths i hx
    · simp only [Set.ofPred_forall]; exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  · exact (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable (s.measurable_lengths i).aemeasurable).mpr
      (s.row_integrable μ pos ci i)

def asDecorated : Decorated :=
  ⟨⟨s.rows,s.model μ,s.admissible μ pos ci⟩,⟨s.decoration⟩⟩

theorem rank_eq : (s.asDecorated μ pos ci).carrier.rank=(∑ i,((s.edges i+1-s.verts i:ℕ):ℝ))*μ.real Set.univ := by
  change (∑ i,((s.edges i+1-s.verts i:ℕ):ℝ)*(μ.map (s.lengths i)).real Set.univ) = _
  simp only [measureReal_def,Measure.map_apply (s.measurable_lengths _) MeasurableSet.univ,Set.preimage_univ,sum_mul]

theorem cost_le : (s.asDecorated μ pos ci).carrier.cost ≤ ∫ x,lengthOn univ x ∂μ := by
  change (∑ i,∫ x,lengthOn univ x ∂μ.map (s.lengths i)) ≤ _
  simp_rw [integral_map (s.measurable_lengths _).aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  rw [← integral_finsetSum _ (fun i _ => s.row_integrable μ pos ci i)]
  exact integral_mono_ae (integrable_finsetSum _ (fun i _ => s.row_integrable μ pos ci i)) ci
    (pos.mono (fun x hx => s.total_length x (fun e => (hx e).le)))

theorem cycle_le : (s.asDecorated μ pos ci).carrier.cycles ≤ ∑ c∈Mesh.cycles G,μ.map (lengthOn c) := by
  let f (t : ↥(Mesh.cycles G)) := μ.map (lengthOn t.val)
  have lift (i : Fin s.rows) (c : ↥(Mesh.cycles (s.graph i))) :
      (μ.map (s.lengths i)).map (lengthOn c.val)=f (s.original ⟨i,c⟩) := by
    rw [Measure.map_map (measurable_lengthOn _) (s.measurable_lengths i)]
    exact congrArg (Measure.map · μ) (funext (s.length_eq i c.val))
  have per (i) : (∑ c∈Mesh.cycles (s.graph i),(μ.map (s.lengths i)).map (lengthOn c)) =
      ∑ c : ↥(Mesh.cycles (s.graph i)),f (s.original ⟨i,c⟩) := by
    rw [← sum_coe_sort (Mesh.cycles (s.graph i)) (fun c => (μ.map (s.lengths i)).map (lengthOn c))]
    exact sum_congr rfl fun c _ => lift i c
  change (∑ i,∑ c∈Mesh.cycles (s.graph i),(μ.map (s.lengths i)).map (lengthOn c)) ≤ _
  simp_rw [per]
  rw [← Fintype.sum_sigma',← sum_coe_sort (Mesh.cycles G) (fun c => μ.map (lengthOn c))]
  let emb : s.Circuit ↪ ↥(Mesh.cycles G) := ⟨s.original,s.original_injective⟩
  change (∑ t,f (emb t))≤∑ t,f t
  rw [← sum_map (f:=f) univ emb]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bot_le)

end
end DistinctCycleLengths.Structure.RowOpening
