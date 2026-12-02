module
public import DistinctCycleLengths.CutoffSmallRank
public import DistinctCycleLengths.MetricFamilies
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform tightness of rank mass implies uniform cost tightness, after
discarding negative-profit samples of each background graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.Subdivision Mesh.EarCount MetricTrees MeasureTheory
open scoped Classical
variable {m n : ℕ}

theorem cycles_plus_one_le_pow (G : Edges m n) (conn : spans G univ) :
    (cycles G).card+1 ≤ 2^(m+1-n) := by
  obtain ⟨T,hT,_⟩ := exists_tree_subset G conn
  let f (s : Finset (Fin m)) := s \ T
  have ev (s) (hs : s ∈ cycles G) := (cycle_minimal ((mem_cycles_iff G s).mp hs)).2.1
  have inj : Set.InjOn f (cycles G) := fun _ hs _ ht =>
    equal_outside_forest (tree_independent G hT) (ev _ hs) (ev _ ht)
  have empty : ∅ ∉ (cycles G).image f := by
    rintro he
    obtain ⟨s,hs,h⟩ := mem_image.mp he
    have sub : s ⊆ T := sdiff_eq_empty_iff_subset.mp h
    exact ((mem_cycles_iff G s).mp hs).1.1.ne_empty ((tree_independent G hT) s sub (ev _ hs))
  have inc : insert ∅ ((cycles G).image f) ⊆ (univ \ T).powerset := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_powerset.mpr (empty_subset _)
    · obtain ⟨s,_,rfl⟩ := mem_image.mp hz
      exact mem_powerset.mpr (fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩)
  have bound := card_le_card inc
  rw [card_insert_of_notMem empty,card_image_of_injOn inj,card_powerset,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
  have size := ((mem_trees G).mp hT).2
  simpa only [show m+1-n=m-T.card by omega] using bound

variable {I : Type*} [Fintype I] (F : MetricFamily I)

def rankAt (i : I) := F.edges i+1-F.vertices i
def rankTail (h : ℕ) : ℝ := ∑ i ∈ univ.filter (fun i => h < rankAt F i),
  (rankAt F i : ℝ)*(F.law i).real Set.univ

def profitCostTail (h : ℕ) : ℝ := ∑ i ∈ univ.filter (fun i => h < (cycles (F.graph i)).card),
  ∫ x in {x | MetricFamily.lengthOn univ x ≤ 2*(rankAt F i : ℝ)}, MetricFamily.lengthOn univ x ∂F.law i

theorem background_cost_tail (adm : F.Admissible) (h : ℕ) :
    profitCostTail F (2^h) ≤ 2*rankTail F h := by
  classical
  let mass (i : I) := (rankAt F i : ℝ)*(F.law i).real Set.univ
  let rich := univ.filter (fun i => 2^h < (cycles (F.graph i)).card)
  let ranks := univ.filter (fun i => h < rankAt F i)
  have subset : rich ⊆ ranks := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have conn : spans (F.graph i) univ := by
      simpa [spans] using (cut_iff_vertex _ _).mp (adm i).2.1
    have bound := cycles_plus_one_le_pow (F.graph i) conn
    change _ ≤ 2^(rankAt F i) at bound
    by_contra! small
    have pow := Nat.pow_le_pow_right (show 0 < 2 by decide) small
    have bigger := (mem_filter.mp hi).2
    omega
  have pos (i : I) : 0 ≤ mass i := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have cost (i : I) : (∫ x in {x | MetricFamily.lengthOn univ x ≤ 2*(rankAt F i : ℝ)},
      MetricFamily.lengthOn univ x ∂F.law i) ≤ 2*mass i := by
    let μ := F.law i
    let U := {x : Fin (F.edges i) → ℝ | MetricFamily.lengthOn univ x ≤ 2*(rankAt F i : ℝ)}
    let : IsFiniteMeasure μ := (adm i).1
    have meas : MeasurableSet U := measurableSet_le (MetricFamily.measurable_lengthOn _) measurable_const
    have good : ∀ᵐ x ∂μ.restrict U, MetricFamily.lengthOn univ x ≤ 2*(rankAt F i : ℝ) := ae_restrict_mem meas
    have b := integral_mono_ae ((adm i).2.2.2.integrableOn (s := U))
      (integrable_const (μ := μ.restrict U) (2*(rankAt F i : ℝ))) good
    rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at b
    have more : μ.real U ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _) (by simp)
    change _ ≤ 2*((rankAt F i : ℝ)*μ.real Set.univ)
    nlinarith [mul_le_mul_of_nonneg_right more (Nat.cast_nonneg (rankAt F i) : (0:ℝ) ≤ rankAt F i)]
  change (∑ i ∈ rich,_) ≤ 2*∑ i ∈ ranks,mass i
  rw [mul_sum]
  exact (sum_le_sum fun i _ => cost i).trans
    (sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => mul_nonneg (by norm_num) (pos i)))

theorem background_cost_tight {ι : ℕ → Type*} [∀ j,Fintype (ι j)] (A : (j : ℕ) → MetricFamily (ι j))
    (adm : ∀ j,(A j).Admissible)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ j,rankTail (A j) h ≤ ε) :
    ∀ ε : ℝ,0 < ε → ∃ H : ℕ,∀ j,profitCostTail (A j) H ≤ ε := by
  intro ε hε
  obtain ⟨h,hh⟩ := tight (ε/2) (half_pos hε)
  exact ⟨2^h,fun j => (background_cost_tail (A j) (adm j) h).trans (by linarith [hh j])⟩

end DistinctCycleLengths.Structure
