module

public import DistinctCycleLengths.MeshGeometric
public import Mathlib.Data.Sym.Card

/-! The distribution of the total length on an arbitrary subset of the
independent geometric coordinates, below the truncation threshold. -/

public section

namespace DistinctCycleLengths.Mesh

open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B t : ℕ}

@[expose] def fiber (I : Type*) [Fintype I] [DecidableEq I] (B t : ℕ) :=
  (univ : Finset (I → Fin (B+1))).filter (fun x => ∑ i, duration (x i) = t)

theorem fiber_sum {x : I → Fin (B+1)} (hx : x ∈ fiber I B t) :
    ∑ i, duration (x i) = t := (mem_filter.mp hx).2

/-- Stars and bars bounds the number of length vectors with a given total.
Subtract one unit at each coordinate and record its remaining multiplicity. -/
theorem geometric_fiber_card (hI : 0 < Fintype.card I) :
    (fiber I B t).card ≤ (t-1).choose (Fintype.card I-1) := by
  classical
  have hsum (x : ↥(fiber I B t)) : (∑ i, (x.val i).val) + Fintype.card I = t := by
    simpa [duration, sum_add_distrib] using fiber_sum x.property
  by_cases h : Fintype.card I ≤ t
  · let encode (x : ↥(fiber I B t)) : Sym I (t - Fintype.card I) :=
      ⟨∑ i, Multiset.replicate (x.val i).val i, by
        simp only [Multiset.card_sum, Multiset.card_replicate]
        have := hsum x
        omega⟩
    have readBack (x : ↥(fiber I B t)) (i : I) :
        (encode x).val.count i = (x.val i).val := by
      simp [encode, Multiset.count_sum', Multiset.count_replicate]
    have inj : Function.Injective encode := by
      intro x z heq
      apply Subtype.ext
      funext i
      apply Fin.ext
      rw [← readBack x i, heq, readBack]
    have hc := Fintype.card_le_of_injective encode inj
    rw [Fintype.card_coe, Sym.card_sym_eq_choose, Nat.add_sub_of_le h] at hc
    have hh : (t-1).choose (t-Fintype.card I) = (t-1).choose (Fintype.card I-1) := by
      exact Nat.choose_symm_of_eq_add (show t-1 = t-Fintype.card I + (Fintype.card I-1) by omega)
    exact hc.trans_eq hh
  · have he : fiber I B t = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      h (by have := hsum ⟨x,hx⟩; omega)
    simp [he]

/-- Every point of the fiber below the absorbing atom has exactly the same
joint mass. This combines the fiber count with the actual product law. -/
theorem geometric_sum_mass (hI : 0 < Fintype.card I) (ht : t ≤ B) :
    (∑ x : I → Fin (B+1), if ∑ i, duration (x i) = t then jointMass x else 0) ≤
      ((t-1).choose (Fintype.card I-1) : ℝ) * (1/2 : ℝ)^t := by
  classical
  have flat (x : I → Fin (B+1)) (hx : x ∈ fiber I B t) : jointMass x = (1/2 : ℝ)^t := by
    have hs := fiber_sum hx
    have hi (i : I) : (x i).val < B := by
      have hb := Finset.single_le_sum (f := fun i => duration (x i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      simp only [duration] at hb hs
      omega
    simp only [jointMass, geomMass, ite_eq_right (Nat.ne_of_lt (hi _)), Finset.prod_pow_eq_pow_sum, hs]
  rw [← sum_filter]
  change ∑ x ∈ fiber I B t, jointMass x ≤ _
  calc
    _ = ∑ _ ∈ fiber I B t, (1/2 : ℝ)^t := sum_congr rfl flat
    _ = ((fiber I B t).card : ℝ) * (1/2 : ℝ)^t := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast geometric_fiber_card (B := B) (t := t) hI)
        (by positivity)

/-- Independence eliminates coordinates outside the chosen set. -/
theorem restrict_expectation (S : Finset I) (f : (↥S → Fin (B+1)) → ℝ) :
    (∑ x : I → Fin (B+1), jointMass x * f (fun i => x i)) =
      ∑ z : ↥S → Fin (B+1), jointMass z * f z := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ : I => Fin (B+1))
  let F := fun u : (↥S → Fin (B+1)) × ({i : I // i ∉ S} → Fin (B+1)) =>
    (jointMass u.1 * f u.1) * jointMass u.2
  have he (x : I → Fin (B+1)) : jointMass x * f (fun i : ↥S => x i) = F (e x) := by
    let a := fun i : ↥S => x i.val
    let b := fun i : {i : I // i ∉ S} => x i.val
    have hsplit : jointMass x = jointMass a * jointMass b := by
      unfold jointMass
      convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) (fun i => geomMass (x i))).symm using 2
      congr 1
      ext i
      simp
    change jointMass x * f a = (jointMass a * f a) * jointMass b
    rw [hsplit, mul_right_comm]
  simp_rw [he]
  rw [Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [F, ← mul_sum, sum_jointMass]

/-- An actual chosen coordinate set has the same upper bound as a full
independent product on just those coordinates. -/
theorem geometric_subset_mass (S : Finset I) (hs : S.Nonempty) (ht : t ≤ B) :
    (∑ x : I → Fin (B+1), if ∑ i : ↥S, duration (x i) = t then jointMass x else 0) ≤
      ((t-1).choose (S.card-1) : ℝ) * (1/2 : ℝ)^t := by
  classical
  have h := restrict_expectation S (B := B)
    (fun y => if ∑ i : ↥S, duration (y i) = t then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  have hcard : 0 < Fintype.card ↥S := by simpa using hs.card_pos
  simpa using geometric_sum_mass hcard ht

end
end DistinctCycleLengths.Mesh
