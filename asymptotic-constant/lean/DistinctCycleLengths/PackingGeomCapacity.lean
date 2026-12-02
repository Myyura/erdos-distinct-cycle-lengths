module

public import DistinctCycleLengths.PackingGeomEvents

/-! Slot loads and edge costs for arbitrary finite families of labelled multigraphs. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.PackingGeom
set_option maxHeartbeats 500000
open Finset Mesh
open scoped Classical

variable {I : Type*} [Fintype I] {B : ℕ} {θ : ℝ}

theorem restrict_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (S : Finset I)
    (F : (↥S → Fin B) → ℝ) (hn : ∀ x, 0 ≤ F x) :
    (∑ x : I → Fin B, weight θ x * F (fun i => x i)) ≤
      ∑ y : ↥S → Fin B, weight θ y * F y := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ : I => Fin B)
  let f (p : (↥S → Fin B) × ({i : I // i ∉ S} → Fin B)) :=
    (weight θ p.1 * F p.1) * weight θ p.2
  have per (x : I → Fin B) : weight θ x * F (fun i => x i) = f (e x) := by
    change weight θ x * _ = (weight θ (fun i : ↥S => x i) * _) * _
    rw [restrict_weight S x,mul_right_comm]; rfl
  simp_rw [per]
  rw [Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [f,← mul_sum,← sum_mul]
  apply mul_le_of_le_one_right (sum_nonneg fun i _ => mul_nonneg (weight_nonneg h0 h1 i) (hn i))
  convert total_le_one h0 h1 {i : I // i ∉ S} B using 1
  congr 1
  ext; simp

private theorem sum_full {J : Type*} [Fintype J] {t B : ℕ} (hs : 0 < Fintype.card J)
    (_ht : 0 < t) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    mass θ (fun x : J → Fin B => ∑ i, len x i = t) ≤ slotKernel θ (t-1) (Fintype.card J-1) := by
  classical
  have hpos : 0 ≤ slotKernel θ (t-1) (Fintype.card J-1) := by
    unfold slotKernel; positivity [sub_nonneg.mpr h1]
  by_cases sz : Fintype.card J ≤ t
  · cases B with
    | zero =>
      have : Nonempty J := Fintype.card_pos_iff.mp hs
      have : IsEmpty (J → Fin 0) := ⟨fun x => Fin.elim0 (x (Classical.choice ‹Nonempty J›))⟩
      simpa [mass] using hpos
    | succ B =>
      let _ : DecidableEq J := Classical.decEq _
      have flat (x : J → Fin (B+1)) (hx : ∑ i, len x i = t) :
          weight θ x = θ^(Fintype.card J)*(1-θ)^(t-Fintype.card J) := by
        have hx' : (∑ i : J, (x i).val) + Fintype.card J = t := by simpa [len,sum_add_distrib] using hx
        have eq : (∑ i : J, (x i).val) = t-Fintype.card J := by omega
        simp only [weight,atom,prod_mul_distrib,prod_const,card_univ,Finset.prod_pow_eq_pow_sum,eq]
      calc
        _ = ((fiber J B t).card : ℝ) * (θ^(Fintype.card J)*(1-θ)^(t-Fintype.card J)) := by
          let A := fiber J B t
          have he (x : J → Fin (B+1)) : x ∈ A ↔ ∑ i, len x i = t := by
            exact ⟨fun hx => (mem_filter.mp hx).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
          calc _ = ∑ x ∈ A, weight θ x := by
                 unfold mass
                 apply sum_congr _ (fun _ _ => rfl)
                 ext x
                 rw [he]; simp only [mem_filter,mem_univ,true_and]
               _ = ∑ _x ∈ A, θ^(Fintype.card J)*(1-θ)^(t-Fintype.card J) :=
                 sum_congr rfl (fun x hx => flat x ((he x).mp hx))
               _ = _ := by simp [nsmul_eq_mul,A]
        _ ≤ ((t-1).choose (Fintype.card J-1) : ℝ) * (θ^(Fintype.card J)*(1-θ)^(t-Fintype.card J)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast geometric_fiber_card (B := B) (t := t) hs)
            (by positivity [sub_nonneg.mpr h1])
        _ = _ := by
          rw [slotKernel,show t-1-(Fintype.card J-1) = t-Fintype.card J by omega]
          have eq : θ^(Fintype.card J) = θ^(Fintype.card J-1)*θ := by rw [← pow_succ]; congr 1; omega
          rw [eq]; ring
  · have no (x : J → Fin B) : (∑ i, len x i) ≠ t := by
      simp [len,sum_add_distrib]; omega
    simpa [mass,no] using hpos

theorem length_slot (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : Finset I) (hs : s.Nonempty)
    {t : ℕ} (ht : 0<t) :
    mass θ (fun x : I → Fin B => cycleLen x s = t) ≤ slotKernel θ (t-1) (s.card-1) := by
  let F (y : ↥s → Fin B) : ℝ := if ∑ i, len y i = t then 1 else 0
  have h := restrict_le h0 h1 s F (fun x => by by_cases h : ∑ i, len x i = t <;> simp only [F,h,ite_true,ite_false] <;> norm_num)
  have eq (x : I → Fin B) : ∑ i : ↥s, len (fun j : ↥s => x j) i = cycleLen x s :=
    sum_coe_sort s (len x)
  simp only [F,mul_ite,mul_one,mul_zero,eq,← sum_filter] at h
  have hh := sum_full (J := ↥s) (B := B) (show 0 < Fintype.card ↥s by simpa using hs.card_pos) ht h0 h1
  simp only [mass,Fintype.card_coe] at hh
  unfold mass
  apply le_trans _ hh
  convert h using 1 <;> congr!

theorem expected_coordinate (i : I) (hp : 0 < θ) (h1 : θ ≤ 1) :
    (∑ x : I → Fin B, weight θ x * (len x i : ℝ)) ≤ 1/θ := by
  classical
  let w (j : I) (a : Fin B) := atom θ a * if j=i then (a.val+1:ℝ) else 1
  have per (x : I → Fin B) : ∏ j, w j (x j) = weight θ x * (len x i : ℝ) := by
    simp only [w,prod_mul_distrib,weight]; simp [len]
  simp_rw [← per]
  rw [← Fintype.prod_sum]
  let rest := fun j : I => ∑ a : Fin B, w j a
  have bound : ∏ j ∈ univ.erase i, rest j ≤ 1 := by
    apply prod_le_one₀
    · intro j _; exact sum_nonneg fun a _ => mul_nonneg (atom_nonneg hp.le h1 _) (by split <;> positivity)
    · intro j hj
      simp [rest,w,(mem_erase.mp hj).1,atom_total,pow_nonneg (sub_nonneg.mpr h1)]
  change ∏ j, rest j ≤ _
  rw [← prod_erase_mul _ _ (mem_univ i)]
  have hn : 0 ≤ rest i := by
    exact sum_nonneg fun a _ => by
      simp only [w,ite_true]; exact mul_nonneg (atom_nonneg hp.le h1 _) (by positivity)
  have full : rest i ≤ 1/θ := by simpa [rest,w] using mean_le h1 hp B
  exact (mul_le_of_le_one_left hn bound).trans full

theorem good_cost {m n : ℕ} (G : Edges m n) (hp : 0 < θ) (h1 : θ ≤ 1) :
    (∑ x : Sample m B with good G x, weight θ x * (∑ e, len x e : ℕ)) ≤ m*(1/θ) := by
  calc _ ≤ ∑ x : Sample m B, weight θ x * (∑ e, len x e : ℕ) :=
         sum_le_sum_of_subset_of_nonneg (filter_subset ..)
           (fun x _ _ => mul_nonneg (weight_nonneg hp.le h1 x) (Nat.cast_nonneg _))
       _ = ∑ e : Fin m, ∑ x : Sample m B, weight θ x * (len x e : ℝ) := by
         simp only [Nat.cast_sum,mul_sum]; rw [sum_comm]
       _ ≤ ∑ _e : Fin m, 1/θ := by
         apply sum_le_sum
         intro e _
         convert expected_coordinate (B := B) e hp h1 using 1
         congr!
       _ = _ := by simp

end DistinctCycleLengths.PackingGeom
