module

public import DistinctCycleLengths.MeshMarginal
public import DistinctCycleLengths.Propagation

/-! Finite product of the first B atoms of a positive geometric law.
There is no absorbing atom, so rejecting lengths above B cannot increase
any load. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.PackingGeom
open Finset
open scoped Classical

abbrev Sample (m B : ℕ) := Fin m → Fin B
def len {I : Type*} {B : ℕ} (x : I → Fin B) (i : I) := (x i).val+1
def atom {B : ℕ} (θ : ℝ) (a : Fin B) := θ*(1-θ)^a.val
def weight {I : Type*} [Fintype I] {B : ℕ} (θ : ℝ) (x : I → Fin B) := ∏ i, atom θ (x i)
def mass {I : Type*} [Fintype I] {B : ℕ} (θ : ℝ) (P : (I → Fin B) → Prop) :=
  ∑ x : I → Fin B with P x, weight θ x
def cycleLen {I : Type*} {B : ℕ} (x : I → Fin B) (s : Finset I) : ℕ := ∑ i ∈ s, len x i

variable {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
include h0 h1 in
theorem atom_nonneg {B} (a : Fin B) : 0 ≤ atom θ a := by
  unfold atom; positivity [sub_nonneg.mpr h1]

include h0 h1 in
theorem atom_le {B} (a : Fin B) : atom θ a ≤ θ :=
  mul_le_of_le_one_right h0 (pow_le_one₀ (sub_nonneg.mpr h1) (by linarith))

variable {I : Type*} [Fintype I] {B : ℕ}
include h0 h1 in
theorem weight_nonneg (x : I → Fin B) : 0 ≤ weight θ x :=
  Finset.prod_nonneg (fun _ _ => atom_nonneg h0 h1 _)

theorem atom_total (θ : ℝ) (B : ℕ) : ∑ a : Fin B, atom θ a = 1-(1-θ)^B := by
  induction B with
  | zero => simp
  | succ B h => rw [Fin.sum_univ_castSucc]; change (∑ a : Fin B, atom θ a) + θ*(1-θ)^B = _
                rw [h,pow_succ]; ring

theorem weight_total (θ : ℝ) (I : Type*) [Fintype I] (B : ℕ) :
    ∑ x : I → Fin B, weight θ x = (1-(1-θ)^B)^(Fintype.card I) := by
  rw [show (∑ x : I → Fin B, weight θ x) = ∏ _i : I, ∑ a : Fin B, atom θ a from
    (Fintype.prod_sum (fun (_ : I) (a : Fin B) => atom θ a)).symm]
  simp [atom_total]

include h0 h1 in
theorem total_le_one (I : Type*) [Fintype I] (B : ℕ) :
    ∑ x : I → Fin B, weight θ x ≤ 1 := by
  rw [weight_total]
  exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
    (by have := pow_nonneg (sub_nonneg.mpr h1) B; linarith)

theorem mean_identity (θ : ℝ) (B : ℕ) :
    θ*(∑ a : Fin B, atom θ a * (a.val+1:ℝ)) +
      ((B:ℝ)*θ+1)*(1-θ)^B = 1 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    change θ*((∑ a : Fin B, atom θ a*(a.val+1:ℝ)) + θ*(1-θ)^B*(B+1)) + _ = _
    push_cast
    rw [pow_succ]
    calc _ = θ * (∑ a : Fin B, atom θ a*(a.val+1:ℝ)) + ((B:ℝ)*θ+1)*(1-θ)^B := by ring
         _ = 1 := ih

include h1 in
theorem mean_le (hp : 0 < θ) (B : ℕ) :
    ∑ a : Fin B, atom θ a * (a.val+1:ℝ) ≤ 1/θ := by
  rw [le_div_iff₀ hp]
  have hn := mul_nonneg (by positivity : 0 ≤ (B:ℝ)*θ+1) (pow_nonneg (sub_nonneg.mpr h1) B)
  linarith [mean_identity θ B]

include h1 in
theorem tail_bound (hp : 0 < θ) {B : ℕ} (hB : 0 < B) : (1-θ)^B ≤ 1/((B:ℝ)*θ) := by
  rw [le_div_iff₀ (by positivity)]
  have hm : 0 ≤ ∑ a : Fin B, atom θ a * (a.val+1:ℝ) := by
    exact sum_nonneg fun a _ => mul_nonneg (atom_nonneg hp.le h1 a) (by positivity)
  have pos := pow_nonneg (sub_nonneg.mpr h1) B
  nlinarith [mean_identity θ B, mul_nonneg hp.le hm]

include h0 h1 in
theorem total_lower (I : Type*) [Fintype I] (B : ℕ) :
    1-(Fintype.card I:ℝ)*(1-θ)^B ≤ ∑ x : I → Fin B, weight θ x := by
  rw [weight_total]
  have hx := pow_nonneg (sub_nonneg.mpr h1) B
  have hy := pow_le_one₀ (sub_nonneg.mpr h1) (show 1-θ ≤ 1 by linarith) (n := B)
  have bound (k : ℕ) : 1-(k:ℝ)*(1-θ)^B ≤ (1-(1-θ)^B)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]; push_cast
      have := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hy)
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (sq_nonneg ((1-θ)^B))]
  exact bound _

theorem restrict_weight (S : Finset I) (x : I → Fin B) :
    weight θ x = weight θ (fun i : ↥S => x i) *
      weight θ (fun i : {i : I // i ∉ S} => x i) := by
  unfold weight
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) (fun i => atom θ (x i))).symm using 2
  congr 1; ext i; simp

include h0 h1 in
theorem mass_mono {P R : (I → Fin B) → Prop} (h : ∀ x, P x → R x) :
    mass θ P ≤ mass θ R := by
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩)
    (fun x _ _ => weight_nonneg h0 h1 x)

include h0 h1 in
theorem mass_union {J : Type*} [Fintype J] (P : J → (I → Fin B) → Prop) :
    mass θ (fun x => ∃ j, P j x) ≤ ∑ j, mass θ (P j) := by
  simp only [mass,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : ∃ j, P j x
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    obtain ⟨j,hj⟩ := h
    have hb := single_le_sum (s := (univ : Finset J)) (f := fun j => if P j x then weight θ x else 0)
      (fun j _ => by split <;> first | exact weight_nonneg h0 h1 _ | exact le_rfl) (mem_univ j)
    simpa [hj] using hb
  · simp [show ∀ j, ¬P j x from fun j hj => h ⟨j,hj⟩]

set_option maxHeartbeats 1200000 in
include h0 h1 in
/-- If the other coordinates determine the selected coordinates uniquely
on an event, its finite product mass is at most θ to their number. -/
theorem private_coordinates (S : Finset I) (P : (I → Fin B) → Prop)
    (unique : ∀ x, P x → ∀ y, P y → (∀ i ∉ S, x i = y i) → x=y) :
    mass θ P ≤ θ^S.card := by
  let outside (x : I → Fin B) := fun i : {i : I // i ∉ S} => x i
  let A := univ.filter P
  have inj : Set.InjOn outside (↑A) := by
    intro x hx y hy eq
    exact unique x (mem_filter.mp hx).2 y (mem_filter.mp hy).2
      (fun i hi => congrFun eq ⟨i,hi⟩)
  have per (x : I → Fin B) : weight θ x ≤ θ^S.card * weight θ (outside x) := by
    rw [restrict_weight S x]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg h0 h1 _)
    calc weight θ (fun i : ↥S => x i) ≤ ∏ _i : ↥S, θ :=
           prod_le_prod₀ (fun _ _ => atom_nonneg h0 h1 _) (fun _ _ => atom_le h0 h1 _)
         _ = θ^S.card := by simp
  calc
    mass θ P ≤ ∑ x ∈ A, θ^S.card * weight θ (outside x) := sum_le_sum (fun x _ => per x)
    _ = ∑ y ∈ A.image outside, θ^S.card * weight θ y := (sum_image (f := fun y => θ^S.card * weight θ y) (g := outside) inj).symm
    _ ≤ ∑ y, θ^S.card * weight θ y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (pow_nonneg h0 _) (weight_nonneg h0 h1 _))
    _ ≤ θ^S.card := by
      rw [← mul_sum]
      apply mul_le_of_le_one_right (pow_nonneg h0 _)
      convert total_le_one h0 h1 {i : I // i ∉ S} B using 1
      congr 1
      ext; simp

end DistinctCycleLengths.PackingGeom
