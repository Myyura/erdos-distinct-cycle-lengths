module

public import DistinctCycleLengths.CutoffErlang
public import DistinctCycleLengths.MetricFamilies
public import DistinctCycleLengths.MeshSubdivisionRows
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The metric law with independent exponential edge lengths. A graph
whose original cycle cardinalities are distinct has cycle measure at
most Lebesgue measure, by the complete exponential series. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open MeasureTheory MetricFamily Poisson Finset Subdivision
open scoped Classical BigOperators ENNReal
noncomputable section

abbrev expProduct (I : Type*) [Fintype I] := Measure.pi (fun _ : I => erlang 0)

instance product_probability (I : Type*) [Fintype I] : IsProbabilityMeasure (expProduct I) :=
  Measure.pi.instIsProbabilityMeasure _

theorem sum_exponentials (j : ℕ) : MeasurePreserving (fun x : Fin (j+1) → ℝ => ∑ i, x i)
    (expProduct (Fin (j+1))) (erlang j) := by
  induction j with
  | zero =>
    have mp := measurePreserving_eval (μ := fun _ : Fin 1 => erlang 0) (0 : Fin 1)
    simpa [Fin.sum_univ_one] using mp
  | succ j ih =>
    have split := measurePreserving_piFinSuccAbove (fun _ : Fin (j+1+1) => erlang 0) 0
    have pair : MeasurePreserving (Prod.map id (fun x : Fin (j+1) → ℝ => ∑ i, x i))
        ((erlang 0).prod (expProduct (Fin (j+1)))) ((erlang 0).prod (erlang j)) := by
      refine ⟨measurable_id.prodMap ih.measurable,?_⟩
      rw [← Measure.map_prod_map _ _ measurable_id ih.measurable,Measure.map_id,ih.map_eq]
    have add : MeasurePreserving (fun p : ℝ × ℝ => p.1+p.2) ((erlang 0).prod (erlang j)) (erlang (j+1)) :=
      ⟨measurable_fst.add measurable_snd, (Measure.conv_comm _ _).trans (erlang_add_exp j)⟩
    convert add.comp (pair.comp split) using 1
    ext x
    exact Fin.sum_univ_succ _

theorem subset_exponentials {I : Type*} [Fintype I] (S : Finset I) (j : ℕ)
    (size : S.card = j+1) : MeasurePreserving (fun x : I → ℝ => ∑ i ∈ S, x i) (expProduct I) (erlang j) := by
  let iso := S.equivFinOfCardEq size
  have separate := measurePreserving_piEquivPiSubtypeProd (fun _ : I => erlang 0) (· ∈ S)
  have restrict : MeasurePreserving (fun (x : I → ℝ) (i : ↥S) => x i) (expProduct I) (expProduct ↥S) :=
    by
      convert measurePreserving_fst.comp separate using 1
      · rfl
      · congr 1; exact Subsingleton.elim _ _
  have rename := measurePreserving_piCongrLeft (fun _ : Fin (j+1) => erlang 0) iso
  convert (sum_exponentials j).comp (rename.comp restrict) using 1
  ext x
  rw [← sum_coe_sort S x]
  simp only [Function.comp_apply]
  rw [← iso.sum_comp]
  exact sum_congr rfl fun i _ => (MeasurableEquiv.piCongrLeft_apply_apply iso (β := fun _ => ℝ) (fun i => x i.val) i).symm

private theorem all_densities {I : Type*} [Fintype I] (j : I → ℕ) (inj : Function.Injective j) (t : ℝ) :
    (∑ i, density (j i) t) ≤ 1 := by
  by_cases ht : 0<t
  · have subtotal : ∑ i ∈ (univ : Finset I).image j, Poisson.mass t i ≤ 1 :=
      sum_le_hasSum _ (fun i _ => mass_nonneg ht.le i) (mass_hasSum t)
    rw [sum_image (fun a _ b _ (eq : j a = j b) => inj eq)] at subtotal
    simp only [density,ht,ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mass_nonneg ht.le (j i))]
    exact ENNReal.ofReal_le_one.mpr subtotal
  · simp [density,ht]

theorem density_budget {I : Type*} [Fintype I] (j : I → ℕ) (inj : Function.Injective j) :
    (∑ i, erlang (j i)) ≤ volume := by
  have split (s : Finset I) : (∑ i ∈ s, erlang (j i)) =
      volume.withDensity (fun t => ∑ i ∈ s, density (j i) t) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      rw [ih]
      exact (withDensity_add_left (measurable_density (j i)) _).symm
  rw [split]
  exact (withDensity_mono (.of_forall (all_densities j inj))).trans_eq withDensity_one

variable {m n : ℕ}
def prototype (G : Edges m n) : MetricFamily (Fin 1) :=
  ⟨fun _ => m,fun _ => n,fun _ => G,fun _ => expProduct (Fin m)⟩

theorem prototype_admissible (G : Edges m n) (conn : connectedOn G univ univ = true) :
    (prototype G).Admissible := by
  intro _
  have coord (e : Fin m) := measurePreserving_eval (μ := fun _ : Fin m => erlang 0) e
  refine ⟨by
    change IsFiniteMeasure (expProduct (Fin m))
    exact ⟨by rw [(product_probability (Fin m)).measure_univ]; exact ENNReal.one_lt_top⟩,conn,?_,?_⟩
  · rw [ae_all_iff]
    exact fun e => (coord e).quasiMeasurePreserving.ae density_pos_ae
  · exact integrable_finsetSum _ fun e _ => (coord e).integrable_comp_of_integrable exp_mean.1

theorem prototype_cost (G : Edges m n) : (prototype G).integratedCost = m := by
  let law := expProduct (Fin m)
  have eval (e : Fin m) := measurePreserving_eval (μ := fun _ : Fin m => erlang 0) e
  have h (e : Fin m) : Integrable (fun x : Fin m → ℝ => x e) law :=
    (eval e).integrable_comp_of_integrable exp_mean.1
  have mean (e : Fin m) : ∫ x, x e ∂law = 1 := by
    calc
      _ = ∫ t, id t ∂(expProduct (Fin m)).map (Function.eval e) :=
        (integral_map (eval e).measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = _ := by rw [(eval e).map_eq]; exact exp_mean.2
  unfold MetricFamily.integratedCost
  rw [Fin.sum_univ_one]
  change ∫ x, ∑ i, x i ∂law = _
  rw [integral_finsetSum _ (fun e _ => h e)]
  simp [mean]

theorem prototype_rank (G : Edges m n) : (prototype G).integratedRank = (m+1-n : ℕ) := by
  unfold MetricFamily.integratedRank
  rw [Fin.sum_univ_one]
  change _ * (expProduct (Fin m)).real Set.univ = _
  rw [measureReal_def,(product_probability (Fin m)).measure_univ,ENNReal.toReal_one,mul_one]
  rfl

theorem prototype_capacity (G : Edges m n) (distinct : Set.InjOn (fun s : Finset (Fin m) => s.card) (cycles G : Set (Finset (Fin m)))) :
    (prototype G).cycleMeasure ≤ volume := by
  let index (s : ↥(cycles G)) := s.val.card - 1
  have size (s : ↥(cycles G)) : s.val.card = index s + 1 := by
    have pos := ((mem_cycles_iff G s.val).mp s.property).1.1.card_pos
    dsimp [index]; omega
  have inj : Function.Injective index := by
    intro s t eq
    exact Subtype.ext (distinct s.property t.property (by change s.val.card = t.val.card; rw [size s,size t,eq]))
  have mp (s : ↥(cycles G)) : (expProduct (Fin m)).map (lengthOn s.val) = erlang (index s) :=
    (subset_exponentials s.val _ (size s)).map_eq
  unfold MetricFamily.cycleMeasure
  rw [Fin.sum_univ_one]
  change (∑ s ∈ cycles G, (expProduct (Fin m)).map (lengthOn s)) ≤ volume
  rw [← sum_coe_sort (cycles G) _]
  simpa only [mp] using density_budget index inj

theorem initial_family (G : Edges m n) (conn : connectedOn G univ univ = true)
    (distinct : Set.InjOn (fun s : Finset (Fin m) => s.card) (cycles G : Set (Finset (Fin m)))) (rpos : 0 < m+1-n) (mpos : 0<m) :
    ∃ F : MetricFamily (Fin 1), F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      F.integratedRank = ((m+1-n:ℕ):ℝ)^2/m ∧ F.integratedCost = ((m+1-n:ℕ):ℝ)^2/m := by
  let r : ℝ := (m+1-n : ℕ)
  let a : ℝ := r/m
  have pos : 0 < a := div_pos (by dsimp [r]; exact_mod_cast rpos) (by exact_mod_cast mpos)
  refine ⟨(prototype G).dilate a,(prototype G).dilate_admissible pos (prototype_admissible G conn),
    (prototype G).dilate_capacity pos (prototype_capacity G distinct),?_,?_⟩
  · rw [MetricFamily.dilate_rank _ pos,prototype_rank]; dsimp [a,r]; ring
  · rw [MetricFamily.dilate_cost _ pos,prototype_cost]; dsimp [a,r]; field_simp

end
end DistinctCycleLengths.Mesh.Cutoff
