module
public import DistinctCycleLengths.RateRound

/-! Finite histories with state-dependent transition probabilities. Each
conditional law is summed before extending the previous history. -/
@[expose] public section
namespace DistinctCycleLengths.RateHistory
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type*} [Fintype Ω]

def mean (p : List Ω → Ω → ℝ) : ℕ → (List Ω → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => mean p n (fun xs => ∑ ω, p xs ω * F (ω::xs))

theorem congr (p : List Ω → Ω → ℝ) (n : ℕ) {F G : List Ω → ℝ}
    (eq : ∀ xs, xs.length=n → F xs=G xs) : mean p n F=mean p n G := by
  induction n generalizing F G with
  | zero => exact eq [] rfl
  | succ n ih =>
    apply ih; intro xs hx
    apply sum_congr rfl; intro ω _; rw [eq _ (by simp [hx])]

theorem mono (p : List Ω → Ω → ℝ) (hp : ∀ xs ω, 0 ≤ p xs ω) (n : ℕ)
    {F G : List Ω → ℝ} (le : ∀ xs, xs.length=n → F xs ≤ G xs) :
    mean p n F ≤ mean p n G := by
  induction n generalizing F G with
  | zero => exact le [] rfl
  | succ n ih =>
    apply ih; intro xs hx; apply sum_le_sum; intro ω _
    apply mul_le_mul_of_nonneg_left _ (hp xs ω)
    exact le _ (by simp [hx])

theorem const (p : List Ω → Ω → ℝ) (norm : ∀ xs, ∑ ω, p xs ω = 1)
    (n : ℕ) (a : ℝ) : mean p n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mean; simpa only [← sum_mul,norm,one_mul] using ih

theorem add (p : List Ω → Ω → ℝ) (n : ℕ) (F G : List Ω → ℝ) :
    mean p n (fun xs => F xs+G xs) = mean p n F+mean p n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [mean,mul_add,sum_add_distrib,ih]

theorem scale (p : List Ω → Ω → ℝ) (n : ℕ) (a : ℝ) (F : List Ω → ℝ) :
    mean p n (fun xs => a*F xs) = a*mean p n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [mean,mul_left_comm _ a,← mul_sum,ih]

theorem sum {I : Type*} (p : List Ω → Ω → ℝ) (n : ℕ) (t : Finset I) (F : I → List Ω → ℝ) :
    mean p n (fun xs => ∑ i ∈ t, F i xs) = ∑ i ∈ t, mean p n (F i) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [mean,mul_sum]
    conv_lhs => arg 3; ext xs; rw [sum_comm]
    rw [ih]

theorem attain (p : List Ω → Ω → ℝ) (hp : ∀ xs ω, 0 ≤ p xs ω) (norm : ∀ xs, ∑ ω, p xs ω = 1)
    (n : ℕ) (F : List Ω → ℝ) : ∃ xs, xs.length=n ∧ mean p n F ≤ F xs := by
  induction n generalizing F with
  | zero => exact ⟨[],rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨xs,hxs,hm⟩ := ih (fun xs => ∑ ω, p xs ω*F (ω::xs))
    have att : ∃ ω, (∑ z, p xs z*F (z::xs)) ≤ F (ω::xs) := by
      by_contra! bad
      obtain ⟨ω,hω⟩ : ∃ ω, 0 < p xs ω := by
        by_contra! nt
        have z : ∑ ω, p xs ω = 0 := sum_eq_zero (fun ω _ => le_antisymm (nt ω) (hp xs ω))
        linarith [norm xs]
      have ht := sum_lt_sum (s := (univ : Finset Ω))
        (f := fun z => p xs z*F (z::xs)) (g := fun z => p xs z*(∑ y, p xs y*F (y::xs)))
        (fun z _ => mul_le_mul_of_nonneg_left (bad z).le (hp xs z))
        ⟨ω,mem_univ _,mul_lt_mul_of_pos_left (bad ω) hω⟩
      rw [← sum_mul,norm xs,one_mul] at ht; exact lt_irrefl _ ht
    obtain ⟨ω,hω⟩ := att
    exact ⟨ω::xs,by simp [hxs],hm.trans hω⟩

end
end DistinctCycleLengths.RateHistory
