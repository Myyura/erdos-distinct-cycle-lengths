module
public import DistinctCycleLengths.RateStageNumbers

/-! The fractional subdivision list for a single early or fallback stage.
The order, label rank and error tolerances are common to every stage. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Mesh PackingGeom Finset
open scoped Classical
noncomputable section

abbrev Scheduled (A : Stage) (n k : ℕ) := A.Sampled k (budgetCount n k) (unitBudget n k)

structure Prepared (A : Stage) (n k j : ℕ) (E : ℝ) : Prop where
  positive : ∀ z : Scheduled A n k, 0 ≤ A.initial z
  rank : ∀ z : Scheduled A n k, (A.edge z).card ≤ k^6
  load : ∀ t : ℕ ⊕ Fin (budgetCount n k),
    (∑ z : Scheduled A n k, if t ∈ A.edge z then A.initial z else 0) ≤ 1
  overlap : ∀ T : Finset (ℕ ⊕ Fin (budgetCount n k)), T.card ≤ k^6 →
    (∑ z : Scheduled A n k, if 2 ≤ (T∩A.edge z).card then
      A.initial z*Real.exp (((j:ℝ)+1)*((T∩A.edge z).card:ℝ)) else 0) ≤ ((k:ℝ)^90)⁻¹
  gain : Real.sqrt n*(sharpCoefficient-E/A.g-E/k) ≤ ∑ z : Scheduled A n k, A.score z*A.initial z

theorem prepare {n k g j : ℕ} (O : OrderScales n k) {E : ℝ} (hE : 20 ≤ E) (hg : 0 < g) (gk : g ≤ k)
    (small : E/(g:ℝ) ≤ 1/2) (y : MeshBlock g → ℝ) (hy : y ∈ feasible multiplicity)
    (profit : sharpCoefficient^2-E/g ≤ objective blockRank blockEdges g y)
    (short : (j:ℝ)+1 ≤ Real.log n/48)
    (sparse : ∀ b : MeshBlock g, 0 < y b → ∀ S : Finset (Occ b.val.2.2),
      ((j:ℝ)+1)*S.card ≤ (Real.log n/48)*EarCount.binaryRank (fun i : S => i.val.val)) :
    ∃ A : Stage, A.g=g ∧ Prepared A n k j E := by
  let R := meshRank y
  let M := meshCost y
  let Q := denominator n k g M
  let A : Stage := ⟨g,Q,y,hy⟩
  let v := unitBudget n k
  let H := budgetCount n k
  let D := k^6
  have r0 : 0 ≤ R := div_nonneg (sum_nonneg fun i _ => mul_nonneg (hy.1 i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have m0 : 0 ≤ M := div_nonneg (sum_nonneg fun i _ => mul_nonneg (hy.1 i) (Nat.cast_nonneg _)) (sq_nonneg _)
  have c1 : 1 ≤ sharpCoefficient := (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ)≤2)).trans sqrt_two_le_coefficient
  have profile := profile_of_profit c1 coefficient_bounds.2 r0 m0 small (mesh_budget y hy)
    (show sharpCoefficient^2-E/g ≤ 2*R-M by simpa [R,M,mesh_profit] using profit)
  have sc := scale_bounds O hg gk profile m0 coefficient_bounds.2
  have vp := O.budget_bounds.1
  have H0 : 0 < H := by exact_mod_cast O.growth_bounds.2.2.2
  have gn : g^2 ≤ k^2 := Nat.pow_le_pow_left gk 2
  have row (i : A.Source) :=
    O.tickets_and_error (Q := Q) (m := A.m i) (q := (cycles (A.graph i)).card) sc.denom_two sc.denom_lower sc.denom_upper
      (by have edgeBound := i.val.1.isLt; change i.val.1.val ≤ 4*k^2; change i.val.1.val < 4*g^2+1 at edgeBound; omega)
      ((A.source_properties i).2.2.trans gn)
  have maxT (i) (x : Sample (A.m i) (k*A.Q)) : ticket v x ≤ D := (Nat.le_add_left _ _).trans ((row i).1 x)
  have kD : g^2 ≤ D := gn.trans (Nat.pow_le_pow_right (by exact_mod_cast O.k_pos : 0<k) (by decide : 2 ≤ 6))
  have tilt := O.tilt_bounds sc.denom_two sc.denom_lower
  let α := (OrderScales.root n^20)⁻¹
  have a0 : 0 ≤ α := by dsimp [α,OrderScales.root]; positivity
  have a1 : α ≤ 1 := by
    have x1 := O.growth_bounds.1
    exact inv_le_one_of_one_le₀ (one_le_pow₀ x1 (n := 20))
  refine ⟨A,rfl,A.initial_nonneg sc.denom_two,?_,?_,?_,?_⟩
  · intro z; exact (A.edge_rank z).trans ((row z.1).1 z.2.1)
  · rintro (t|b)
    · exact A.single_length H0 sc.denom_two t
    · exact (A.single_budget hg vp H0 sc.denom_two b).trans sc.budget
  · intro T card
    have bound := A.weighted_overlap hg H0 sc.denom_two maxT kD ((j:ℝ)+1) (Real.log n/48) α
      (by positivity) short a0 a1 sparse tilt.1 tilt.2.1 T card
    apply bound.trans; apply le_trans _ tilt.2.2
    exact mul_le_mul_of_nonneg_right sc.mass (by positivity)
  · apply le_trans _ (A.total_rank hg H0 sc.denom_two maxT (ε := 1/(k:ℝ)) (fun i => (row i).2))
    apply le_trans _ sc.gain
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right hE (Nat.cast_nonneg _)

end
end DistinctCycleLengths.RateList
