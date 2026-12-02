module

public import DistinctCycleLengths.PackingRounding
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Field

/-! Private labels for finite groups of packing outcomes. The label mass
is exactly one. Conditional slot and pair loads are controlled before
the matching theorem is applied. -/
@[expose] public section
namespace DistinctCycleLengths.PackingLabels
open Finset
open scoped Classical
noncomputable section
variable {B E V : Type*} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq V]

abbrev Member (group : E → B) (b : B) := {e : E // group e = b}
abbrev Port (N : B → ℕ) := (b : B) × Fin (N b)
abbrev Candidate (group : E → B) (N : B → ℕ) := (l : Port N) × Member group l.1

def mass (group : E → B) (w : E → ℝ) (b : B) := ∑ e : Member group b, w e.val

def probability (group : E → B) (w : E → ℝ) {N : B → ℕ} (z : Candidate group N) :=
  w z.2.val / mass group w z.1.1

def privateSet (N : B → ℕ) : Finset (V ⊕ Port N) := (univ : Finset (Port N)).map Function.Embedding.inr

def edge (group : E → B) (N : B → ℕ) (slots : E → Finset V) (z : Candidate group N) :
    Finset (V ⊕ Port N) := (slots z.2.val).disjSum {z.1}

omit [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq V] in
@[simp] theorem length_mem (group : E → B) (N : B → ℕ) (slots : E → Finset V)
    (z : Candidate group N) (v : V) : Sum.inl v ∈ edge group N slots z ↔ v ∈ slots z.2.val := by simp [edge]

omit [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq V] in
@[simp] theorem port_mem (group : E → B) (N : B → ℕ) (slots : E → Finset V)
    (z : Candidate group N) (p : Port N) : Sum.inr p ∈ edge group N slots z ↔ z.1=p := by simp [edge,eq_comm]

theorem sum_groups (group : E → B) (f : E → ℝ) : ∑ b, mass group f b = ∑ e, f e := by
  simpa [mass,Fintype.sum_sigma] using (Equiv.sigmaFiberEquiv group).sum_comp f

omit [Fintype B] in
theorem mass_nonneg (group : E → B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (b) :
    0 ≤ mass group w b := sum_nonneg fun e _ => hw e.val

theorem sum_candidates (group : E → B) (w : E → ℝ) (N : B → ℕ) (f : E → ℝ) :
    (∑ z : Candidate group N, probability group w z * f z.2.val) =
      ∑ b, ((N b : ℝ)/mass group w b)*mass group (fun e => w e*f e) b := by
  simp only [Fintype.sum_sigma,probability]
  apply sum_congr rfl
  intro b _
  change (∑ _i : Fin (N b), ∑ e : Member group b, w e.val / mass group w b * f e.val) =
    ((N b : ℝ)/mass group w b) * ∑ e : Member group b, w e.val*f e.val
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl; intro e _
  ring

theorem candidate_load (group : E → B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (N : B → ℕ)
    {α : ℝ} (ha : 0 ≤ α) (cap : ∀ b, (N b : ℝ) ≤ α*mass group w b)
    (f : E → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (∑ z : Candidate group N, probability group w z * f z.2.val) ≤ α*∑ e, w e*f e := by
  rw [sum_candidates,← sum_groups group (fun e => w e*f e),mul_sum]
  apply sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg group _ (fun e => mul_nonneg (hw e) (hf e)) b)
  by_cases h : mass group w b = 0
  · simp [h,ha]
  · exact (div_le_iff₀ (lt_of_le_of_ne (mass_nonneg group w hw b) (Ne.symm h))).mpr (cap b)

theorem event_load (group : E → B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (N : B → ℕ)
    {α : ℝ} (ha : 0 ≤ α) (cap : ∀ b, (N b : ℝ) ≤ α*mass group w b)
    (A : E → Prop) [DecidablePred A] :
    (∑ z ∈ univ.filter (fun z : Candidate group N => A z.2.val), probability group w z) ≤
      α * ∑ e ∈ univ.filter A, w e := by
  have h := candidate_load group w hw N ha cap (fun e => if A e then 1 else 0)
    (fun e => by split_ifs <;> norm_num)
  simpa only [mul_ite,mul_one,mul_zero,sum_filter] using h

theorem one_label_event (group : E → B) (w : E → ℝ) (N : B → ℕ)
    (p : Port N) (A : E → Prop) [DecidablePred A] :
    (∑ z ∈ univ.filter (fun z : Candidate group N => z.1 = p ∧ A z.2.val), probability group w z) =
      (∑ e : Member group p.1, if A e.val then w e.val else 0)/mass group w p.1 := by
  rw [sum_filter,Fintype.sum_sigma, sum_eq_single p]
  · simp only [true_and,probability,sum_div]
    apply sum_congr rfl
    intro e _; split_ifs <;> simp
  · intro p' _ hne
    exact sum_eq_zero (fun z _ => ite_eq_right (fun a => hne a.1))
  · simp

theorem normalized (group : E → B) (w : E → ℝ) (N : B → ℕ)
    (pos : ∀ p : Port N, 0 < mass group w p.1) (p : Port N) :
    (∑ z ∈ univ.filter (fun z : Candidate group N => z.1=p), probability group w z) = 1 := by
  have h := one_label_event group w N p (fun _ => True)
  simp only [and_true,ite_true] at h
  rw [h]; exact div_self (pos p).ne'

theorem mixed_load (group : E → B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (N : B → ℕ)
    (p : Port N) {a : ℝ} (ha : 0 < a) (hp : a ≤ mass group w p.1) (A : E → Prop) [DecidablePred A]
    (hA : (∑ e ∈ univ.filter A, w e) ≤ 1) :
    (∑ z ∈ univ.filter (fun z : Candidate group N => z.1=p ∧ A z.2.val), probability group w z) ≤ 1 / a := by
  rw [one_label_event]
  have sub : (∑ e : Member group p.1, if A e.val then w e.val else 0) ≤ ∑ e ∈ univ.filter A, w e := by
    rw [sum_filter,← sum_groups group (fun e => if A e then w e else 0)]
    exact single_le_sum (fun b _ => mass_nonneg group (fun e => if A e then w e else 0) (fun e => by split_ifs <;> simp [hw]) b) (mem_univ p.1)
  exact (div_le_div_of_nonneg_right (sub.trans hA) (ha.trans_le hp).le).trans
    (one_div_le_one_div_of_le ha hp)

/-- Only sufficiently heavy bins receive private labels. -/
def quota (mass : B → ℝ) (α a : ℝ) (b : B) : ℕ := if a ≤ mass b then ⌊α*mass b⌋₊ else 0

omit [Fintype B] [DecidableEq B] in
theorem quota_le (W : B → ℝ) (hw : ∀ b, 0 ≤ W b) {α a : ℝ} (ha : 0 ≤ α) (b) :
    (quota W α a b : ℝ) ≤ α*W b := by
  unfold quota
  split_ifs
  · exact Nat.floor_le (mul_nonneg ha (hw b))
  · simpa using mul_nonneg ha (hw b)

omit [Fintype B] [DecidableEq B] in
theorem quota_large (W : B → ℝ) (α a : ℝ) (l : Port (quota W α a)) : a ≤ W l.1 := by
  by_contra! hn
  have := l.2.isLt
  simp [quota,not_le.mpr hn] at this

omit [Fintype B] [DecidableEq B] in
theorem quota_loss (W : B → ℝ) (hw : ∀ b, 0 ≤ W b) {α a : ℝ} (ha' : α ≤ 1)
    (cut : 0 ≤ a) (b) : α*W b - (a+1) ≤ quota W α a b := by
  unfold quota
  split_ifs with h
  · linarith [Nat.lt_floor_add_one (α*W b)]
  · simp; nlinarith [mul_le_of_le_one_left (hw b) ha',not_le.mp h]

end
end DistinctCycleLengths.PackingLabels
