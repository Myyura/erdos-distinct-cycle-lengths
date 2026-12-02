module
public import DistinctCycleLengths.Limit
public import Mathlib.Analysis.SpecificLimits.Basic
public import DistinctCycleLengths.Padding
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Section 2. Geometric subdivision slots and the passage from a packed
graph at each integer scale to a lower bound at every vertex order. -/
@[expose] public section
namespace DistinctCycleLengths
open SimpleGraph Finset Filter
open scoped Topology

/-- j and t are offset by one: the old cycle has j+1 edges and the
target length is t+1. Only entries with j ≤ t are summed. -/
noncomputable def slotKernel (θ : ℝ) (t j : ℕ) : ℝ :=
  θ * (θ^j * (1-θ)^(t-j) * t.choose j)

theorem sum_slotKernel (θ : ℝ) (t : ℕ) :
    ∑ j ∈ range (t+1), slotKernel θ t j = θ := by
  simp only [slotKernel, ← mul_sum, ← add_pow]
  simp

theorem smoothed_capacity {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (t : ℕ) (counts : ℕ → ℝ) (cap : ∀ j, counts j ≤ 1) :
    ∑ j ∈ range (t+1), counts j * slotKernel θ t j ≤ θ := by
  apply le_trans _ (sum_slotKernel θ t).le
  apply sum_le_sum
  intro j _
  have hn : 0 ≤ slotKernel θ t j := by unfold slotKernel; positivity [sub_nonneg.mpr h1]
  exact mul_le_of_le_one_left hn (cap j)

/-- Exact mass of the even original cycle lengths, used for bipartite graphs. -/
theorem even_slotKernel (θ : ℝ) (t : ℕ) :
    (∑ j ∈ range (t+1), if Odd j then slotKernel θ t j else 0) =
      θ/2 * (1 - (1-2*θ)^t) := by
  let term (j : ℕ) := θ^j * (1-θ)^(t-j) * (t.choose j : ℝ)
  have sum : ∑ j ∈ range (t+1), term j = 1 := by simp [term, ← add_pow]
  have alt : ∑ j ∈ range (t+1), (-1:ℝ)^j * term j = (1-2*θ)^t := by
    convert (add_pow (-θ) (1-θ) t).symm using 1
    · apply sum_congr rfl
      intro j _
      rw [show -θ = (-1)*θ by ring, mul_pow]
      dsimp [term]
      ring
    · ring_nf
  have split : 2 * (∑ j ∈ range (t+1), if Odd j then term j else 0) =
      (∑ j ∈ range (t+1), term j) - (∑ j ∈ range (t+1), (-1:ℝ)^j * term j) := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rcases Nat.even_or_odd j with he | ho
    · simp [he.neg_one_pow,Nat.not_odd_iff_even.mpr he]
    · simp [ho,ho.neg_one_pow,two_mul]
  rw [sum,alt] at split
  have form (j : ℕ) : (if Odd j then slotKernel θ t j else 0) =
      θ * (if Odd j then term j else 0) := by split <;> simp [*,slotKernel,term]
  simp only [form,← mul_sum]
  rw [← split]
  ring

/-- A concrete rank and order budget at scale Q. The graph is already
assembled, with distinct cycle lengths both within and across the copies. -/
def PackedAt (l u : ℝ) (Q : ℕ) : Prop :=
  ∃ (a : ℕ) (G : SimpleGraph (Fin a)), G.Connected ∧ DistinctLengths G ∧
    (a : ℝ) ≤ (u * Q)^2 ∧ l * Q ≤ rank G

/-- Exact use of the integer scale floor(sqrt(n)/u). -/
theorem surplus_of_packed {n : ℕ} (hn : 0 < n) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 < u)
    (hp : PackedAt l u ⌊Real.sqrt n / u⌋₊) :
    l/u - (l+1)/Real.sqrt n ≤ surplus n := by
  let x := Real.sqrt n
  let Q := ⌊x/u⌋₊
  have hx : 0 < x := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hx2 : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hQ : (Q:ℝ) ≤ x/u := Nat.floor_le (div_nonneg hx.le hu.le)
  have hQ' : x/u < Q + 1 := Nat.lt_floor_add_one _
  have bound := (le_div_iff₀ hu).mp hQ
  obtain ⟨a,G,hg,hd,ha,hr⟩ := hp
  change (a:ℝ) ≤ (u*Q)^2 at ha
  have ha' : a ≤ n := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg Q) hu.le) bound 2
    exact_mod_cast (show (a:ℝ) ≤ n by nlinarith)
  have := hg.nonempty
  have hpad := pad_surplus (Fin.pos_iff_nonempty.mpr this) ha'
  have he := edgeCount_le_extremalEdges hd
  have graph : (edgeCount G : ℝ) + n ≤ (extremalEdges n : ℝ) + a := by
    exact_mod_cast (show edgeCount G + n ≤ extremalEdges n + a by omega)
  rw [rank_eq_of_connected hg] at hr
  have low := mul_le_mul_of_nonneg_left hQ'.le hl
  change l/u - (l+1)/x ≤ ((extremalEdges n:ℝ)-n)/x
  rw [le_div_iff₀ hx,sub_mul,div_mul_cancel₀ _ hx.ne']
  change l * (Q:ℝ) ≤ _ at hr
  have swap : l/u*x = l*(x/u) := by ring
  rw [swap]
  linarith

theorem eventual_lower_of_packed {l u : ℝ} (hl : 0 ≤ l) (hu : 0 < u)
    (pack : ∀ᶠ Q in atTop, PackedAt l u Q) {a : ℝ} (ha : a < l/u) :
    ∀ᶠ n in atTop, a < surplus n := by
  have sqrtTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have scale := (tendsto_nat_floor_atTop (α := ℝ)).comp (sqrtTop.atTop_div_const hu)
  have small : Tendsto (fun n : ℕ => (l+1)/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrtTop
  filter_upwards [scale.eventually pack, eventually_gt_atTop 0,
    small.eventually_lt_const (sub_pos.mpr ha)] with n hQ hn he
  linarith [surplus_of_packed hn hl hu hQ]

end DistinctCycleLengths
