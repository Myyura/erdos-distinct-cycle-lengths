module
public import DistinctCycleLengths.RateSourceOverlap
public import DistinctCycleLengths.PackingGeomBounds

/-! The finite list of budgeted geometric subdivisions of one unit-edge
multigraph. The cut is imposed coordinatewise before budget marking. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Finset Mesh PackingGeom RateOverlap
open scoped Classical
noncomputable section
variable {m n B H : ℕ}

def ticket (v : ℕ) (x : Sample m B) := (∑ e, len x e)/v+1
abbrev Outcome (m B H v : ℕ) := Draw (Fin m) B H (ticket v)
def labels (G : Edges m n) {v : ℕ} (z : Outcome m B H v) := slots (fun i : Occ G => i.val) z
def legal (G : Edges m n) {v : ℕ} (z : Outcome m B H v) := good G z.1 ∧ Function.Injective z.2
def retained (G : Edges m n) (θ : ℝ) {v : ℕ} (z : Outcome m B H v) :=
  if legal G z then law θ z else 0

theorem retained_bounds (G : Edges m n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {v : ℕ} (z : Outcome m B H v) :
    0 ≤ retained G θ z ∧ retained G θ z ≤ law θ z := by
  have nn : 0 ≤ law θ z := mul_nonneg (weight_nonneg h0 h1 _) (by positivity)
  unfold retained; split_ifs <;> simp [nn]

theorem ticket_cost (v : ℕ) (hv : 0 < v) (x : Sample m B) :
    (∑ e, len x e) ≤ v*(ticket v x) ∧ ((ticket v x):ℝ) ≤ ((∑ e, len x e):ℕ)/(v:ℝ)+1 := by
  constructor
  · have e := Nat.mod_add_div (∑ e, len x e) v
    have lt := Nat.mod_lt (∑ e, len x e) hv
    unfold ticket; rw [mul_add,mul_one]; omega
  · unfold ticket; push_cast
    apply add_le_add_left
    apply (le_div_iff₀ (by exact_mod_cast hv)).mpr
    exact_mod_cast Nat.div_mul_le_self (∑ e, len x e) v

theorem ticket_max (v : ℕ) (x : Sample m B) : ticket v x ≤ m*B/v+1 := by
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  have h := sum_le_sum (s := univ) (f := len x) (g := fun _ => B)
    (fun e _ => (x e).isLt)
  simpa [len] using h

private theorem budget_mass (P : (Fin B → Fin H) → Prop) :
    (∑ y, if P y then ((H:ℝ)^B)⁻¹ else 0) = RateBudget.mass P := by
  rw [← sum_filter]; simp [RateBudget.mass,div_eq_mul_inv]

private theorem budget_whole (hH : 0 < H) (q : ℕ) :
    (∑ _y : Fin q → Fin H, ((H:ℝ)^q)⁻¹) = 1 := by simp [show (H:ℝ)≠0 by exact_mod_cast hH.ne']

theorem retained_total (G : Edges m n) {v D : ℕ} (hH : 0 < H) (bound : ∀ x : Sample m B, ticket v x ≤ D)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1-m*(1-θ)^B-(2*m+(cycles G).card^2)*θ-(D:ℝ)^2/H ≤
      ∑ z : Outcome m B H v, retained G θ z := by
  let loss := (D:ℝ)^2/H
  have loss0 : 0 ≤ loss := by dsimp [loss]; positivity
  let wg := PackingGeom.weight θ (I := Fin m) (B := B)
  have goodMass := good_lower (B := B) h0 h1 G
  have total := total_le_one (θ := θ) h0 h1 (Fin m) B
  have per (x : Sample m B) :
      (if good G x then wg x else 0) - wg x*loss ≤
        ∑ y, retained G θ (⟨x,y⟩ : Outcome m B H v) := by
    by_cases goodx : good G x
    · let P (y : Fin (ticket v x) → Fin H) := ¬Function.Injective y
      have dup : RateBudget.mass P ≤ loss := (RateBudget.duplicate_draws hH).trans (by
        dsimp [loss]; gcongr; exact_mod_cast bound x)
      have split : (∑ y, retained G θ (⟨x,y⟩ : Outcome m B H v)) + wg x*RateBudget.mass P = wg x := by
        rw [← budget_mass,mul_sum,← sum_add_distrib]
        calc
          _ = ∑ _y : Fin (ticket v x) → Fin H, wg x*((H:ℝ)^(ticket v x))⁻¹ := by
            apply sum_congr rfl; intro y _
            by_cases inj : Function.Injective y <;> simp [retained,legal,goodx,inj,P,law,wg]
          _ = wg x := by rw [← mul_sum,budget_whole hH,mul_one]
      have used := mul_le_mul_of_nonneg_left dup (weight_nonneg h0 h1 x)
      rw [ite_eq_left goodx]; change wg x*_ ≤ _ at used; linarith only [split,used]
    · simp only [ite_eq_right goodx,zero_sub]
      exact (neg_nonpos.mpr (mul_nonneg (weight_nonneg h0 h1 x) loss0)).trans
        (sum_nonneg fun y _ => (retained_bounds G h0 h1 (⟨x,y⟩ : Outcome m B H v)).1)
  have all := sum_le_sum (s := univ) (fun x _ => per x)
  rw [sum_sub_distrib,← sum_mul,← sum_filter] at all
  rw [Fintype.sum_sigma]
  have good' : 1-m*(1-θ)^B-(2*m+(cycles G).card^2)*θ ≤ ∑ x : Sample m B with good G x, wg x := by
    convert goodMass using 1
    unfold PackingGeom.mass; apply sum_congr _ (fun _ _ => rfl); ext; simp
  have tot : (∑ x : Sample m B, wg x) ≤ 1 := by
    convert total using 2; ext; simp
  change _-loss ≤ _
  linarith only [good',all,mul_le_mul_of_nonneg_right tot loss0]

theorem length_load (G : Edges m n) {v : ℕ} (hH : 0 < H) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℕ) :
    (∑ z : Outcome m B H v, if Sum.inl t ∈ labels G z then retained G θ z else 0) ≤
      PackingGeom.mass θ (fun x : Sample m B => good G x ∧ hit G x t) := by
  rw [Fintype.sum_sigma]; unfold PackingGeom.mass; rw [sum_filter]
  rw [show instDecidableEqFin m = Classical.decEq (Fin m) from Subsingleton.elim _ _]
  apply sum_le_sum; intro x _
  by_cases hx : good G x ∧ hit G x t
  · rw [ite_eq_left hx]
    calc
      _ ≤ ∑ y, law θ (⟨x,y⟩ : Outcome m B H v) := by
        apply sum_le_sum; intro y _; split_ifs
        · exact (retained_bounds G h0 h1 _).2
        · exact mul_nonneg (weight_nonneg h0 h1 x) (by positivity)
      _ = _ := by simp only [law,← mul_sum,budget_whole hH,mul_one]
  · rw [ite_eq_right hx]
    apply le_of_eq; apply sum_eq_zero; intro y _
    have miss : ¬((Sum.inl t ∈ labels G (⟨x,y⟩ : Outcome m B H v)) ∧ legal G ⟨x,y⟩) := by
      intro h; apply hx; refine ⟨h.2.1,?_⟩; simpa [labels,slots,hit] using h.1
    unfold retained; split_ifs <;> tauto

set_option maxHeartbeats 500000 in
theorem budget_load (G : Edges m n) {v : ℕ} (hv : 0 < v) (hH : 0 < H) (θ : ℝ)
    (hp : 0 < θ) (h1 : θ ≤ 1) (b : Fin H) :
    (∑ z : Outcome m B H v, if Sum.inr b ∈ labels G z then retained G θ z else 0) ≤
      (((m:ℝ)/θ)/v+1)/H := by
  rw [Fintype.sum_sigma]
  let wg := PackingGeom.weight θ (I := Fin m) (B := B)
  have per (x : Sample m B) : (∑ y, if Sum.inr b ∈ labels G (⟨x,y⟩ : Outcome m B H v) then retained G θ ⟨x,y⟩ else 0) ≤
      wg x*((((∑ e, len x e):ℕ)/(v:ℝ)+1)/H) := by
    let P (y : Fin (ticket v x) → Fin H) := b ∈ univ.image y
    have charge := (RateBudget.single_draw (q := ticket v x) hH b).trans
      (div_le_div_of_nonneg_right (ticket_cost v hv x).2 (Nat.cast_nonneg H))
    apply le_trans _ (mul_le_mul_of_nonneg_left charge (weight_nonneg hp.le h1 x))
    change _ ≤ wg x*RateBudget.mass P
    rw [← budget_mass,mul_sum]; apply sum_le_sum; intro y _
    by_cases hi : P y
    · have hm : Sum.inr b ∈ labels G (⟨x,y⟩ : Outcome m B H v) := by simpa [P,labels,slots] using hi
      simp only [ite_eq_left hi,ite_eq_left hm]
      exact (retained_bounds G hp.le h1 _).2
    · have hn : Sum.inr b ∉ labels G (⟨x,y⟩ : Outcome m B H v) := by simpa [P,labels,slots] using hi
      simp [hi,hn]
  apply (sum_le_sum (s := univ) (fun x _ => per x)).trans
  have units : (∑ x : Sample m B, wg x*((∑ e, len x e):ℕ)) ≤ (m:ℝ)/θ := by
    simp_rw [Nat.cast_sum,mul_sum]; rw [sum_comm]
    calc
      _ ≤ ∑ _e : Fin m, 1/θ := sum_le_sum (fun i _ => by
        convert expected_coordinate (θ := θ) (B := B) i hp h1 using 2; ext; simp)
      _ = _ := by simp; ring
  have tot := total_le_one (θ := θ) hp.le h1 (Fin m) B
  calc
    _ = (((∑ x : Sample m B, wg x*((∑ e, len x e):ℕ))/v)+(∑ x, wg x))/H := by
      simp only [mul_div_assoc',← sum_div,mul_add,mul_one,sum_add_distrib]
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H); exact add_le_add
                  (div_le_div_of_nonneg_right units (Nat.cast_nonneg v)) (by
                    convert tot using 2; ext; simp)

end
end DistinctCycleLengths.RateList
