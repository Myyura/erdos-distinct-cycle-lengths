module

public import DistinctCycleLengths.V2Packing

/-! Edge loads, intercepts and the algebra of the two joins in Appendix B. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState

open Finset MeasureTheory Set
open DistinctCycleLengths.MetricFamily
open scoped Classical

/-- Weights and intercepts in one fixed common state. -/
structure Label where
  weight : ℝ
  height : ℝ

def join (scale penalty : ℝ) (x y : Label) : Label :=
  ⟨scale*x.weight*y.weight,
   scale*(x.height*y.weight+x.weight*y.height)-penalty*x.weight*y.weight⟩

/-- Summing over the independent pairs gives the product of the marginals.
The same formula applies to distributions after incorporating masses in
both coordinates of each input. -/
theorem sum_join {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (x : ι → Label) (y : κ → Label) (a b : ℝ) :
    (∑ i ∈ S, ∑ j ∈ T, (join a b (x i) (y j)).weight) =
        a*(∑ i ∈ S, (x i).weight)*(∑ j ∈ T, (y j).weight) ∧
    (∑ i ∈ S, ∑ j ∈ T, (join a b (x i) (y j)).height) =
        a*((∑ i ∈ S, (x i).height)*(∑ j ∈ T, (y j).weight) +
           (∑ i ∈ S, (x i).weight)*(∑ j ∈ T, (y j).height)) -
        b*(∑ i ∈ S, (x i).weight)*(∑ j ∈ T, (y j).weight) := by
  constructor
  · simp only [join, mul_assoc, ← mul_sum, ← sum_mul]
  · simp only [join, mul_add, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]

theorem two_sum_budget {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (x : ι → Label) (y : κ → Label)
    (hx : ∑ i ∈ S, (x i).weight = 1) (hy : ∑ j ∈ T, (y j).weight = 1) :
    (∑ i ∈ S, ∑ j ∈ T, (join 1 2 (x i) (y j)).weight) = 1 ∧
    (∑ i ∈ S, ∑ j ∈ T, (join 1 2 (x i) (y j)).height) =
      (∑ i ∈ S, (x i).height) + (∑ j ∈ T, (y j).height) - 2 := by
  simpa [hx,hy] using sum_join S T x y 1 2

theorem cap_pair_marginals {x y z : ℝ} (h₁ : x+y=1) (h₂ : x+z=1) (h₃ : y+z=1) :
    x=1/2 ∧ y=1/2 ∧ z=1/2 := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem three_cut_pair_budget {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (x : ι → Label) (y : κ → Label)
    (hx : ∑ i ∈ S, (x i).weight = 1/2) (hy : ∑ j ∈ T, (y j).weight = 1/2) :
    (∑ i ∈ S, ∑ j ∈ T, (join 2 (16/3) (x i) (y j)).weight) = 1/2 ∧
    (∑ i ∈ S, ∑ j ∈ T, (join 2 (16/3) (x i) (y j)).height) =
      (∑ i ∈ S, (x i).height) + (∑ j ∈ T, (y j).height) - 4/3 := by
  obtain ⟨weight,height⟩ := sum_join S T x y 2 (16/3)
  rw [weight,height,hx,hy]
  constructor <;> ring

/-- Load at most one pays at most the total edge length, including bridges
of load zero. Cycles are edge sets in the labelled multigraph model. -/
theorem weight_cost_le {m : ℕ} (S : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℝ) (x : Fin m → ℝ) (hx : ∀ e, 0 ≤ x e)
    (load : ∀ e, (∑ t ∈ S, if e ∈ t then w t else 0) ≤ 1) :
    ∑ t ∈ S, w t * lengthOn t x ≤ lengthOn univ x := by
  classical
  have expand (t : Finset (Fin m)) : w t * lengthOn t x =
      ∑ e : Fin m, (if e ∈ t then w t else 0) * x e := by
    simp [lengthOn, mul_sum, ite_mul]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [← sum_mul]
  simpa using mul_le_mul_of_nonneg_right (load e) (hx e)

/-- An intercept budget and feasible edge loads imply the graphwise price
constraint directly on the original positive edge lengths. -/
theorem graph_cover {m n : ℕ} (G : Mesh.Edges m n) (p : ℝ → ℝ)
    (x : Fin m → ℝ) (hx : ∀ e, 0 < x e)
    (a : Finset (Fin m) → Label)
    (load : ∀ e, (∑ t ∈ Mesh.cycles G, if e ∈ t then (a t).weight else 0) ≤ 1)
    (budget : 2*((m+1-n : ℕ):ℝ) ≤ ∑ t ∈ Mesh.cycles G, (a t).height)
    (lines : ∀ t ∈ Mesh.cycles G, (a t).height-(a t).weight*lengthOn t x ≤ p (lengthOn t x)) :
    2*((m+1-n : ℕ):ℝ) - lengthOn univ x ≤ ∑ t ∈ Mesh.cycles G, p (lengthOn t x) := by
  have cost := weight_cost_le (Mesh.cycles G) (fun t => (a t).weight) x (fun e => (hx e).le) load
  have total := sum_le_sum lines
  rw [sum_sub_distrib] at total
  linarith only [cost, budget, total]

/-- The numerical comparison after a global price and its area have been proved. -/
theorem coefficient_lt_of_area {p : ℝ → ℝ} (hp : IsCyclePrice p)
    (area : (∫ t in Ioi 0, p t) ≤ 2.4856437801652563) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 := by
  have sq := (lemma_5_3 hp).trans area
  have hr : (2.4856437801652563 : ℝ) < 1.57659245849^2 := by norm_num
  have bound : sharpCoefficient < 1.57659245849 :=
    by nlinarith only [sq.trans_lt hr, sq_nonneg (sharpCoefficient-1.57659245849)]
  exact ⟨bound,bound.trans (by norm_num)⟩

end DistinctCycleLengths.V2.TwoState
