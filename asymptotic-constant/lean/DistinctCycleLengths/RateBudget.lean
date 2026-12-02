module
public import DistinctCycleLengths.RateRound
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-! Integer edge-budget labels for the prescribed-order construction.
Independent uniform draws allow direct product estimates. Outcomes with
a duplicate draw are discarded, at cost at most q²/H. -/
@[expose] public section
namespace DistinctCycleLengths.RateBudget
open Finset
open scoped Classical
noncomputable section
variable {q H t : ℕ}

def mass (P : (Fin q → Fin H) → Prop) : ℝ :=
  ((univ.filter P).card:ℝ)/(H:ℝ)^q

theorem mass_univ (hH : 0 < H) : mass (q := q) (H := H) (fun _ => True) = 1 := by
  simp [mass,show (H:ℝ) ≠ 0 by exact_mod_cast hH.ne']

theorem mass_mono {P R : (Fin q → Fin H) → Prop} (incl : ∀ x, P x → R x) : mass P ≤ mass R := by
  unfold mass; apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr; apply card_le_card; intro x hx
  simp only [mem_filter,mem_univ,true_and] at *; exact incl x hx

theorem mass_union {J : Type*} [Fintype J] (P : J → (Fin q → Fin H) → Prop) :
    mass (fun x => ∃ j, P j x) ≤ ∑ j, mass (P j) := by
  unfold mass; rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let U : Finset (Fin q → Fin H) := univ.biUnion (fun j => univ.filter (P j))
  calc
    _ ≤ (U.card:ℝ) := by
      apply Nat.cast_le.mpr; apply card_le_card; intro x hx
      simp only [mem_filter,mem_univ,true_and] at hx
      obtain ⟨j,hj⟩ := hx
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    _ ≤ _ := by exact_mod_cast (card_biUnion_le : U.card ≤ ∑ j, (univ.filter (P j)).card)

theorem private_draws (hH : 0 < H) (S : Finset (Fin q)) (P : (Fin q → Fin H) → Prop)
    (unique : ∀ x, P x → ∀ y, P y → (∀ i ∉ S, x i=y i) → x=y) : mass P ≤ (H:ℝ)⁻¹^S.card := by
  let A := univ.filter P
  let f (x : A) : ↥(Sᶜ) → Fin H := fun i => x.val i.val
  have inj : Function.Injective f := by
    intro x y eq; apply Subtype.ext
    apply unique x.val (mem_filter.mp x.property).2 y.val (mem_filter.mp y.property).2
    intro i hi
    exact congrFun eq ⟨i,mem_compl.mpr hi⟩
  have card := Fintype.card_le_of_injective f inj
  have cover : (Sᶜ).card+S.card=q := by simp
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at card
  have H0 : (0:ℝ) < H := by exact_mod_cast hH
  unfold mass; apply (div_le_iff₀ (pow_pos H0 _)).mpr
  calc
    _ ≤ (H:ℝ)^(Sᶜ).card := by exact_mod_cast card
    _ = (H:ℝ)⁻¹^S.card*(H:ℝ)^q := by rw [← congrArg (fun n => (H:ℝ)^n) cover,pow_add,inv_pow]; field_simp

theorem fixed_draws (hH : 0 < H) (p : Fin t → Fin q) (inj : Function.Injective p) (target : Fin t → Fin H) :
    mass (fun x => ∀ j, x (p j)=target j) ≤ (H:ℝ)⁻¹^t := by
  let S := univ.map (⟨p,inj⟩ : Fin t ↪ Fin q)
  have card : S.card=t := by simp [S]
  conv_rhs => rw [← card]
  apply private_draws hH S
  intro x hx y hy off; funext i
  by_cases hi : i ∈ S
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi; exact (hx j).trans (hy j).symm
  · exact off i hi

theorem overlap_draws (hH : 0 < H) (A : Finset (Fin H)) :
    mass (fun x : Fin q → Fin H => t ≤ (univ.filter (fun i => x i ∈ A)).card) ≤
      ((q:ℝ)*A.card/H)^t := by
  let W := (Fin t → Fin q) × (Fin t → ↥A)
  let event (z : W) (x : Fin q → Fin H) := Function.Injective z.1 ∧ ∀ j, x (z.1 j)=(z.2 j).val
  have h (x : Fin q → Fin H) (hit : t ≤ (univ.filter (fun i => x i ∈ A)).card) : ∃ z, event z x := by
    let S := univ.filter fun i => x i ∈ A
    let p : Fin t ↪ ↥S := (Fin.castLEEmb (show t ≤ Fintype.card (↥S) by simpa using hit)).trans (Fintype.equivFin _).symm.toEmbedding
    exact ⟨⟨fun j => (p j).val,fun j => ⟨x (p j).val,(mem_filter.mp (p j).property).2⟩⟩,Subtype.val_injective.comp p.injective,fun _ => rfl⟩
  apply (mass_mono h).trans; apply (mass_union event).trans
  calc
    _ ≤ ∑ _z : W, (H:ℝ)⁻¹^t := by
      apply sum_le_sum; intro z _
      by_cases ok : Function.Injective z.1
      · exact (mass_mono (P := event z) (fun _ hx => hx.2)).trans (fixed_draws hH z.1 ok (fun j => (z.2 j).val))
      · simp [mass,event,ok]
    _ = _ := by simp [W,div_eq_mul_inv,mul_pow]

theorem duplicate_draws (hH : 0 < H) :
    mass (fun x : Fin q → Fin H => ¬Function.Injective x) ≤ (q:ℝ)^2/H := by
  let event (ij : Fin q × Fin q) (x : Fin q → Fin H) := ij.1 ≠ ij.2 ∧ x ij.1=x ij.2
  have h (x : Fin q → Fin H) (bad : ¬Function.Injective x) : ∃ ij, event ij x := by
    unfold Function.Injective at bad; push Not at bad
    obtain ⟨i,j,eq,ne⟩ := bad; exact ⟨⟨i,j⟩,ne,eq⟩
  apply (mass_mono h).trans; apply (mass_union event).trans
  calc
    _ ≤ ∑ _ij : Fin q × Fin q, (H:ℝ)⁻¹ := by
      apply sum_le_sum; intro ij _
      apply le_trans (private_draws hH {ij.1} (event ij) ?_) (by simp)
      intro x hx y hy outside; funext i
      by_cases eq : i = ij.1
      · subst i; exact hx.2.trans ((outside ij.2 (by simpa using hx.1.symm)).trans hy.2.symm)
      · exact outside i (by simpa using eq)
    _ = _ := by simp [sq,div_eq_mul_inv]

theorem single_draw (hH : 0 < H) (v : Fin H) :
    mass (fun x : Fin q → Fin H => v ∈ univ.image x) ≤ (q:ℝ)/H := by
  let f := fun x : Fin q → Fin H => 1 ≤ (univ.filter (fun i => x i ∈ ({v}:Finset (Fin H)))).card
  have h (x : Fin q → Fin H) (hx : v ∈ univ.image x) : f x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact card_pos.mpr ⟨i,by simp⟩
  simpa using (mass_mono h).trans (overlap_draws (q := q) (t := 1) hH {v})

end
end DistinctCycleLengths.RateBudget
