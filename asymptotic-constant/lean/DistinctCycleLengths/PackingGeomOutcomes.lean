module
public import DistinctCycleLengths.PackingRealization
public import DistinctCycleLengths.PackingAsymptotic
public import DistinctCycleLengths.PackingGeomBounds

/-! The finite matching instance associated to truncated geometric subdivisions. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.PackingGeom
open Finset Mesh PackingLabels
open HypergraphMatching (load)
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (m n : I → ℕ) (G : (i : I) → Edges (m i) (n i)) (u : I → ℝ)
variable {B : ℕ} (Q : ℕ)

abbrev Accepted (B : ℕ) := {p : Outcomes m B // good (G p.1) p.2}

def acceptedWeight (p : Accepted m n G B) := (Q:ℝ)*u p.val.1*weight (theta Q) p.val.2

omit [DecidableEq I] in
theorem accepted_sum (f : Outcomes m B → ℝ) :
    (∑ p : Accepted m n G B, f p.val) =
      ∑ i, ∑ x : Sample (m i) B with good (G i) x, f ⟨i,x⟩ := by
  classical
  rw [← sum_subtype (univ.filter (fun p : Outcomes m B => good (G p.1) p.2)) (by simp) f]
  simp only [sum_filter,Fintype.sum_sigma]

omit [DecidableEq I] in
theorem accepted_load (P : Outcomes m B → Prop) [DecidablePred (fun p : Accepted m n G B => P p.val)] :
    load (acceptedWeight m n G u Q) (fun p => P p.val) =
      ∑ i, (Q:ℝ)*u i*mass (theta Q) (fun x : Sample (m i) B => good (G i) x ∧ P ⟨i,x⟩) := by
  simp only [load,sum_filter,acceptedWeight]
  let f (p : Outcomes m B) := if P p then (Q:ℝ)*u p.1*weight (theta Q) p.2 else 0
  calc _ = ∑ a : Accepted m n G B, f a.val := by
         apply sum_congr rfl; intro a _; by_cases h : P a.val <;> simp [f,h]
       _ = _ := ?_
  rw [accepted_sum m n G f]
  dsimp only [f]
  simp only [mass,mul_sum,sum_filter,mul_ite,mul_zero]
  apply sum_congr rfl; intro i _
  refine sum_congr ?_ ?_
  · ext; simp
  · intro x _; by_cases h : good (G i) x <;> by_cases hh : P ⟨i,x⟩ <;> simp [h,hh]

theorem type_load (i : I) :
    load (acceptedWeight (B := B) m n G u Q) (fun p => p.val.1=i) =
      (Q:ℝ)*u i * mass (theta Q) (fun x : Sample (m i) B => good (G i) x) := by
  rw [accepted_load m n G u Q (fun p : Outcomes m B => p.1=i)]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne; simp [ne,mass]
  · simp

theorem all_weight (hQ : 2 ≤ Q) (hu : ∀ i, 0 ≤ u i) :
    (∑ p : Accepted m n G B, acceptedWeight m n G u Q p) ≤ (∑ i,u i)*Q := by
  have q0 : 0<(Q:ℝ) := by positivity
  have h1 : theta Q ≤ 1 := by unfold theta; exact (div_le_one q0).mpr (by exact_mod_cast (show 1≤Q by omega))
  have h0 : 0 ≤ theta Q := by unfold theta; positivity
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset I)) (g := fun p : Accepted m n G B => p.val.1)
    (fun _ _ => mem_univ _),sum_mul]
  apply sum_le_sum; intro i _
  change load (acceptedWeight m n G u Q) (fun p : Accepted m n G B => p.val.1 = i) ≤ _
  rw [type_load,mul_comm (u i) Q]
  apply mul_le_of_le_one_right (mul_nonneg q0.le (hu i))
  apply le_trans (sum_le_univ_sum_of_nonneg (fun x => weight_nonneg h0 h1 x))
  convert total_le_one h0 h1 (Fin (m i)) B using 1
  congr!

omit [DecidableEq I] in
theorem expected_bill (hQ : 2 ≤ Q) (hu : ∀ i, 0 ≤ u i) :
    (∑ p : Accepted m n G B, acceptedWeight m n G u Q p*(bill m p.val:ℝ)) ≤
      (∑ i, u i*(m i:ℝ))*Q^2 := by
  unfold acceptedWeight
  rw [accepted_sum m n G (fun p => (Q:ℝ)*u p.1*weight (theta Q) p.2*(bill m p:ℝ))]
  calc _ = ∑ i,(Q:ℝ)*u i*(∑ x : Sample (m i) B with good (G i) x,
           weight (theta Q) x *(∑ e, len x e : ℕ)) := by
             simp only [mul_sum,mul_assoc,bill]
       _ ≤ _ := cost_load m n G u Q hQ hu

omit [Fintype I] [DecidableEq I] in
theorem bill_bound (p : Outcomes m B) : bill m p ≤ m p.1 * B := by
  calc _ ≤ ∑ _e : Fin (m p.1), B := sum_le_sum fun e _ => (p.2 e).isLt
       _ = _ := by simp

omit [Fintype I] [DecidableEq I] in
theorem slot_le_bill {p : Outcomes m B} {t : ℕ} (ht : t ∈ slotsNat m n G p) : t ≤ bill m p := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp ht
  exact sum_le_sum_of_subset (subset_univ s)

def encodedSlots (K : ℕ) (p : Outcomes m B) : Finset (Fin (K+1)) :=
  (slotsNat m n G p).image fun t => ⟨min t K,Nat.lt_succ_of_le (min_le_right ..)⟩

omit [Fintype I] [DecidableEq I] in
theorem encoded_hit (K : ℕ) (p : Outcomes m B) (hp : bill m p ≤ K) (v : Fin (K+1)) :
    v ∈ encodedSlots m n G K p ↔ hit (G p.1) p.2 v.val := by
  constructor
  · intro hv
    obtain ⟨t,ht,eq⟩ := mem_image.mp hv
    have vv : t = v.val := by simpa [Nat.min_eq_left ((slot_le_bill m n G ht).trans hp)] using congrArg Fin.val eq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact ⟨⟨s,hs⟩,vv⟩
  · rintro ⟨s,hs⟩
    apply mem_image.mpr
    exact ⟨v.val,mem_image.mpr ⟨s.val,s.property,hs⟩,Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ v.isLt))⟩

omit [Fintype I] [DecidableEq I] in
theorem slots_hit {p : Outcomes m B} (t : ℕ) :
    t ∈ slotsNat m n G p ↔ hit (G p.1) p.2 t := by
  constructor
  · rintro ht; obtain ⟨s,hs,eq⟩ := mem_image.mp ht; exact ⟨⟨s,hs⟩,eq⟩
  · rintro ⟨s,eq⟩; exact mem_image.mpr ⟨s.val,s.property,eq⟩

end DistinctCycleLengths.PackingGeom
