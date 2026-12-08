module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Recovering the transfer-current coefficients from the determinant pencil.
Only the nonzero eigenvalues contribute polynomial factors. -/
public section
namespace DistinctCycleLengths.SpanningTree
open Finset Polynomial
open scoped Classical

private theorem product_coeff {ι : Type*} (S : Finset ι) (v : ι → ℝ) (j : ℕ) :
    (∏ i ∈ S, (1 + C (v i) * X : ℝ[X])).coeff j =
      ∑ U ∈ S.powersetCard j, ∏ i ∈ U, v i := by
  rw [prod_one_add,finsetSum_coeff]
  have term (U : Finset ι) : (∏ i ∈ U, C (v i) * X).coeff j =
      if U.card = j then ∏ i ∈ U, v i else 0 := by
    simp only [prod_mul_distrib,← map_prod,prod_const,coeff_C_mul_X_pow]
    by_cases h : j = U.card
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [term,← sum_filter]
  congr 1
  ext U
  simp

private theorem coefficients {τ ι : Type*} (T : Finset τ) (k : τ → ℕ) (weight : τ → ℝ) (N : ℝ)
    (S : Finset ι) (v : ι → ℝ)
    (pgf : ∀ z : ℝ, ∑ t ∈ T, weight t * (1+z)^(k t) = N * ∏ i ∈ S, (1+z*v i)) (j : ℕ) :
    (∑ t ∈ T, weight t * ((k t).choose j : ℝ)) = N * ∑ U ∈ S.powersetCard j, ∏ i ∈ U, v i := by
  let : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  have h : (∑ t ∈ T, C (weight t) * (1+X : ℝ[X])^(k t)) = C N * ∏ i ∈ S, (1+C (v i)*X) := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,eval_add,eval_one,eval_X,
      mul_comm (v _) x] using pgf x
  have hc := congrArg (fun p : ℝ[X] => p.coeff j) h
  simpa only [finsetSum_coeff,coeff_one_add_X_pow,coeff_C_mul,product_coeff] using hc

theorem weightedCompressedCoefficients {τ ι : Type*} [Fintype ι]
    (T : Finset τ) (k : τ → ℕ) (d : ℕ) (hk : ∀ t ∈ T, k t ≤ d)
    (weight : τ → ℝ) (N : ℝ) (hN : 0 < N) (eigen : ι → ℝ) (he : ∀ i, 0 ≤ eigen i ∧ eigen i ≤ 1)
    (pgf : ∀ z : ℝ, ∑ t ∈ T, weight t * (1+z)^(k t) = N * ∏ i, (1+z*eigen i)) :
    ∃ v : Fin d → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ ∀ j : ℕ,
      (∑ t ∈ T, weight t * ((k t).choose j : ℝ)) =
        N * ∑ U ∈ (univ : Finset (Fin d)).powersetCard j, ∏ i ∈ U, v i := by
  let S := univ.filter (fun i => eigen i ≠ 0)
  have reduced (z : ℝ) : ∑ t ∈ T, weight t * (1+z)^(k t) = N * ∏ i ∈ S, (1+z*eigen i) := by
    rw [pgf]
    congr 1
    symm
    apply prod_subset S.subset_univ
    intro i _ hi
    have h : eigen i = 0 := by simpa [S] using hi
    simp [h]
  have hd : S.card ≤ d := by
    by_contra! bad
    have h := coefficients T k weight N S eigen reduced S.card
    have hz : ∑ t ∈ T, weight t * ((k t).choose S.card : ℝ) = 0 := sum_eq_zero fun t ht => by
      simp [Nat.choose_eq_zero_of_lt ((hk t ht).trans_lt bad)]
    rw [hz,powersetCard_self,sum_singleton] at h
    have pos : 0 < ∏ i ∈ S, eigen i := prod_pos fun i hi =>
      lt_of_le_of_ne (he i).1 (mem_filter.mp hi).2.symm
    exact (mul_pos hN pos).ne h
  let f : ↥S ↪ Fin d := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).toEmbedding.trans (Fin.castLEEmb hd)
  let v : Fin d → ℝ := Function.extend f (fun i : ↥S => eigen i.val) 0
  have at_f (i : ↥S) : v (f i) = eigen i.val := f.injective.extend_apply ..
  have off (j : Fin d) (hj : ¬ ∃ i, f i = j) : v j = 0 :=
    Function.extend_apply' _ _ _ hj
  refine ⟨v,?_,?_⟩
  · intro j
    by_cases inR : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := inR; rw [at_f]; exact he _
    · rw [off j inR]; exact ⟨le_rfl,zero_le_one⟩
  apply coefficients T k weight N univ v
  intro z
  rw [reduced]
  congr 1
  calc
    ∏ i ∈ S, (1+z*eigen i) = ∏ i : ↥S, (1+z*v (f i)) := by simp only [at_f]; exact (prod_attach S _).symm
    _ = ∏ j ∈ univ.map f, (1+z*v j) := by simp
    _ = _ := prod_subset (subset_univ _) fun j _ hj => by
      simp only [mem_map,mem_univ,true_and] at hj
      simp [off j hj]
theorem compressedCoefficients {τ ι : Type*} [Fintype ι]
    (T : Finset τ) (k : τ → ℕ) (d : ℕ) (hk : ∀ t ∈ T, k t ≤ d)
    (N : ℝ) (hN : 0 < N) (eigen : ι → ℝ) (he : ∀ i, 0 ≤ eigen i ∧ eigen i ≤ 1)
    (pgf : ∀ z : ℝ, ∑ t ∈ T, (1+z)^(k t) = N * ∏ i, (1+z*eigen i)) :
    ∃ v : Fin d → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ ∀ j : ℕ,
      ((∑ t ∈ T, (k t).choose j : ℕ) : ℝ) =
        N * ∑ U ∈ (univ : Finset (Fin d)).powersetCard j, ∏ i ∈ U, v i := by
  have h := weightedCompressedCoefficients T k d hk (fun _ => 1) N hN eigen he (by simpa using pgf)
  simpa using h
end DistinctCycleLengths.SpanningTree
