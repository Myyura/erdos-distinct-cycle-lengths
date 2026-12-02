module

public import DistinctCycleLengths.HypergraphMatching
public import DistinctCycleLengths.PackingMultiplicities
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Integer edge multiplicities with exact private-label demands and additive
control of every subset load. Each rounded-down fibre is topped up on one of
its own edges. The denominator can be chosen arbitrarily large. -/
@[expose] public section
namespace DistinctCycleLengths.HypergraphMatching
open Finset HadwigerLean
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def fibre (owner : E → V) (v : V) := univ.filter (fun e => owner e = v)

theorem exact_label_rounding (P : Finset V) (owner : E → V) (howner : ∀ e, owner e ∈ P)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (full : ∀ v ∈ P, (∑ e ∈ fibre owner v, w e) = 1) {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ D : ℕ, N < D ∧ ∃ count : E → ℕ,
      (∀ v ∈ P, ∑ e ∈ fibre owner v, count e = D) ∧
      (∀ S : Finset E, ((∑ e ∈ S, count e : ℕ) : ℝ) ≤ D*((∑ e ∈ S, w e)+η)) := by
  let L := Fintype.card E
  let D := N + ⌈(L : ℝ)^2/η⌉₊ + 1
  have hD : N < D := by dsimp [D]; omega
  have big : (L : ℝ)^2 ≤ (D : ℝ)*η := by
    apply (div_le_iff₀ hη).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [D]; omega))
  let fl (e : E) := ⌊(D : ℝ)*w e⌋₊
  let total (v : V) := ∑ e ∈ fibre owner v, fl e
  let rem (v : V) := D-total v
  have fbound (e) : (fl e : ℝ) ≤ D*w e := Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (hw e))
  have exactMean (v) (hv : v ∈ P) : (∑ e ∈ fibre owner v, (D:ℝ)*w e) = D := by
    rw [← mul_sum,full v hv,mul_one]
  have tle (v) (hv : v ∈ P) : total v ≤ D := by
    have le := sum_le_sum (s := fibre owner v) (fun e _ => fbound e)
    rw [exactMean v hv,← Nat.cast_sum] at le
    exact_mod_cast le
  have remBound (v) (hv : v ∈ P) : rem v ≤ L := by
    have h := sum_le_sum (s := fibre owner v) (fun e _ => (Nat.lt_floor_add_one ((D:ℝ)*w e)).le)
    rw [exactMean v hv,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum] at h
    have z : D ≤ total v + (fibre owner v).card := by exact_mod_cast h
    have z' := card_le_univ (fibre owner v)
    dsimp [rem,L]
    omega
  have nonempty (v) (hv : v ∈ P) : (fibre owner v).Nonempty := by
    by_contra! bad
    have := full v hv
    simp [bad] at this
  let pick (v : V) (hv : v ∈ P) := (nonempty v hv).choose
  have picked (v) (hv : v ∈ P) : pick v hv ∈ fibre owner v := (nonempty v hv).choose_spec
  let count (e) := fl e + if e = pick (owner e) (howner e) then rem (owner e) else 0
  refine ⟨D,hD,count,?_,?_⟩
  · intro v hv
    have spread (e) (he : e ∈ fibre owner v) :
        count e = fl e + if e = pick v hv then rem v else 0 := by
      have eq := (mem_filter.mp he).2
      dsimp only [count]
      subst v; rfl
    rw [sum_congr rfl spread,sum_add_distrib,sum_ite_eq',ite_eq_left (picked v hv)]
    exact Nat.add_sub_of_le (tle v hv)
  · intro S
    have bound (e) : (count e : ℝ) ≤ D*w e + L := by
      unfold count
      split_ifs
      · rw [Nat.cast_add]
        exact add_le_add (fbound e) (Nat.cast_le.mpr (remBound (owner e) (howner e)))
      · simpa using (fbound e).trans (le_add_of_nonneg_right (Nat.cast_nonneg L))
    rw [Nat.cast_sum]
    have sumB := sum_le_sum (s := S) (fun e _ => bound e)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at sumB
    have le : (S.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast card_le_univ S
    nlinarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg L)]

variable [Fintype V]

/-- Uniform weighted matching with private labels. Other vertex loads and
pair loads may lie a fixed positive amount below their caps. The result
uses actual disjoint candidate edges and misses at most ξ|V| private labels. -/
theorem weighted_full_labels (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (r : ℕ) (hr : 2 ≤ r) (uniform : ∀ e, (edge e).card = r)
    (P : Finset V) (owner : E → V) (owns : ∀ e, owner e ∈ P)
    (privateLabel : ∀ e, ∀ v ∈ P, v ∈ edge e ↔ owner e = v)
    (full : ∀ v ∈ P, (∑ e ∈ fibre owner v, w e) = 1)
    {ξ η : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hη : 0 < η)
    (capacity : ∀ v ∉ P, (∑ e ∈ univ.filter (fun e => v ∈ edge e), w e) ≤ 1-η)
    (pairs : ∀ v u : V, v ≠ u →
      (∑ e ∈ univ.filter (fun e => v ∈ edge e ∧ u ∈ edge e), w e) ≤ Theorem2.matchingMu r ξ - η) :
    ∃ M : Finset E,
      Set.Pairwise (M : Set E) (fun e f => Disjoint (edge e) (edge f)) ∧
      ((P \ M.biUnion edge).card : ℝ) ≤ ξ*Fintype.card V := by
  let μ := Theorem2.matchingMu r ξ
  have mu : 0 < μ := by
    unfold μ Theorem2.matchingMu
    have : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  obtain ⟨D,hD,c,labels,bound⟩ := exact_label_rounding P owner owns w hw full hη ⌈1/μ⌉₊
  have pos : 0 < D := by omega
  let H := expanded edge c
  have one : 1 ≤ μ*(D:ℝ) := by
    rw [mul_comm]
    apply (div_le_iff₀ mu).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hD.le)
  have fulldeg (v) (hv : v ∈ P) : H.degree v = D := by
    rw [expanded_degree,← sum_filter]
    have eq : univ.filter (fun e => v ∈ edge e) = fibre owner v := by
      ext e; simp [fibre,privateLabel e v hv]
    rw [eq,labels v hv]
  have cap (v) (_ : v ∈ H.vertices) : H.degree v ≤ D := by
    by_cases hv : v ∈ P
    · exact (fulldeg v hv).le
    · rw [expanded_degree,← sum_filter]
      have b := bound (univ.filter (fun e => v ∈ edge e))
      exact_mod_cast (show ((∑ e ∈ univ.filter (fun e => v ∈ edge e), c e : ℕ):ℝ) ≤ (D:ℝ) by
        nlinarith [mul_le_mul_of_nonneg_left (capacity v hv) (Nat.cast_nonneg D : (0:ℝ)≤D)])
  let B := max 1 H.maxCodegree
  have small : (B : ℝ) ≤ μ * D := by
    rw [show (B:ℝ) = max 1 (H.maxCodegree : ℝ) by simp [B]]
    apply max_le one
    have upper : H.maxCodegree ≤ ⌊μ*(D:ℝ)⌋₊ := by
      apply Finset.sup_le
      intro v _
      apply Finset.sup_le
      intro u hu
      apply Nat.le_floor
      rw [expanded_codegree,← sum_filter]
      have b := bound (univ.filter (fun e => v ∈ edge e ∧ u ∈ edge e))
      have pr := pairs v u (mem_erase.mp hu).1.symm
      change _ ≤ μ - η at pr
      nlinarith [mul_le_mul_of_nonneg_left pr (Nat.cast_nonneg D : (0:ℝ)≤D)]
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg mu.le (Nat.cast_nonneg D)))
  obtain ⟨S,hS,cov⟩ := saturate_full_degree H D B r ξ hr hξ hξ1 pos (le_max_left ..)
    small (fun e _ => uniform e.1) cap (le_max_right ..) P (subset_univ _) fulldeg
  obtain ⟨pairwise,eq⟩ := project_matching edge c S hS
  refine ⟨S.image Sigma.fst,pairwise,?_⟩
  rw [eq]
  simpa only [H,expanded,card_univ] using cov

end
end DistinctCycleLengths.HypergraphMatching
