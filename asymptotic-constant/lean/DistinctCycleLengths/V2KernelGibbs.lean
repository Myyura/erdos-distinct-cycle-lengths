module
public import DistinctCycleLengths.V2KernelDeletionCharacters

/-! The mixed-degree deletion comparison uses a positive reference on each
pair consisting of a physical cycle and an edge outside that cycle. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Real Finset Mesh
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A single reference term in the log-sum bound, including zero child mass. -/
theorem reference_tangent {u w R : ℝ} (hu : 0 ≤ u) (hw : 0 < w) (href : 0 < R) :
    u * log R + u - w * R ≤ u * log (u / w) := by
  by_cases z : u = 0
  · simp [z, (mul_pos hw href).le]
  · have t := log_tangent hu (mul_pos hw href)
    rw [log_mul hw.ne' href.ne', mul_add] at t
    rw [log_div z hw.ne', mul_sub]
    linarith only [t]

variable {m n : ℕ} (G : Edges m n)

def referenceGain (u R : Fin m → Actual G → ℝ) :=
  ∑ c : Actual G, ((∑ d ∈ c.valᶜ, u d c * log (R d c)) +
    (((m : ℝ) - 1) - ∑ d ∈ c.valᶜ, R d c) * deletionMean G u c)

/-- Tangency is applied on exactly the deletions retaining this cycle. -/
theorem reference_cycle (u R : Fin m → Actual G → ℝ) (hm : 2 ≤ m)
    (positive : ∀ d c, 0 ≤ u d c) (zero : ∀ d c, d ∈ c.val → u d c = 0)
    (href : ∀ d c, d ∉ c.val → 0 < R d c) (c : Actual G) :
    (∑ d ∈ c.valᶜ, u d c * log (R d c)) +
      (((m : ℝ) - 1) - ∑ d ∈ c.valᶜ, R d c) * deletionMean G u c ≤
      ∑ d, u d c * log (u d c / deletionMean G u c) := by
  let w := deletionMean G u c
  have support (f : Fin m → ℝ → ℝ) (fz : ∀ d, f d 0 = 0) :
      (∑ d ∈ c.valᶜ, f d (u d c)) = ∑ d, f d (u d c) := by
    apply sum_subset (subset_univ _)
    intro e _ miss
    rw [zero e c (by simpa using miss), fz]
  have balance : (∑ d ∈ c.valᶜ, u d c) = ((m : ℝ) - 1) * w :=
    (support (fun _ x => x) (fun _ => rfl)).trans (deletion_mean_balance G u hm c)
  have wp : 0 ≤ w := div_nonneg (sum_nonneg fun d _ => positive d c)
    (by exact_mod_cast (by omega : 0 ≤ (m : ℤ) - 1))
  change _ + _ * w ≤ ∑ d, u d c * log (u d c / w)
  rcases eq_or_lt_of_le wp with z | h
  · have hs : ∑ d, u d c = 0 := by
      rw [deletion_mean_balance G u hm c]; change _ * w = 0; rw [←z,mul_zero]
    have zeros (d : Fin m) := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun d _ => positive d c)).mp hs d (mem_univ d)
    simp [zeros,←z]
  · have b := sum_le_sum (s:=c.valᶜ) (fun d hd =>
      reference_tangent (positive d c) h (href d c (mem_compl.mp hd)))
    simp only [sum_sub_distrib,sum_add_distrib,balance,←mul_sum] at b
    rw [←support (fun _ x => x * log (x / w)) (by simp)]
    linarith only [b]

/-- The Gibbs estimate before the graph-specific bounds on charges,
chords, claws and compact loss are inserted. -/
theorem deletion_gibbs (u R : Fin m → Actual G → ℝ) (hm : 2 ≤ m)
    (positive : ∀ d c, 0 ≤ u d c) (zero : ∀ d c, d ∈ c.val → u d c = 0)
    (href : ∀ d c, d ∉ c.val → 0 < R d c) :
    (∑ d, ∑ c, entropyValue (u d c)) + entropySlope * referenceGain G u R ≤
      ((m : ℝ) - 1) * ∑ c, entropyValue (deletionMean G u c) := by
  rw [deletion_entropy_identity G u hm positive]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ entropySlope_pos.le
  exact sum_le_sum fun c _ => reference_cycle G u R hm positive zero href c

/-- The compact loss allowance leaves a strictly positive reserve at the
current structural coefficient. -/
theorem mixed_reference_reserve :
    (0.56465 : ℝ) < 3398/1557 - entropySlope * (33/25) := by
  unfold entropySlope kappa
  have lp := log_pos (by norm_num : 1 < (2 : ℝ))
  field_simp [lp.ne']
  linarith only [log_two_gt_d9]

/-- Incorporate the mixed branch's geometric charge estimate and the
same-coefficient scores of all deletion children. The input on charges
is strictly local to the Gibbs reference; it does not mention the
parent's entropy score or payment. -/
theorem mixed_reference_score (u R : Fin m → Actual G → ℝ) (hm : 2 ≤ m)
    (positive : ∀ d c, 0 ≤ u d c) (zero : ∀ d c, d ∈ c.val → u d c = 0)
    (href : ∀ d c, d ∉ c.val → 0 < R d c)
    (children : ∀ d, (3398/1557 : ℝ) * ((m : ℝ) - n) ≤ ∑ c, entropyValue (u d c))
    (charges : (3398/1557 : ℝ) * n - entropySlope * (33/25) ≤
      entropySlope * referenceGain G u R) :
    (0.56465 : ℝ) < ((m : ℝ)-1) * ((∑ c, entropyValue (deletionMean G u c)) -
        (3398/1557 : ℝ) * ((m : ℝ) - n + 1)) := by
  have scores := sum_le_sum (s:=univ) (fun d _ => children d)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at scores
  nlinarith only [scores, charges, deletion_gibbs G u R hm positive zero href,
    mixed_reference_reserve]

end
end DistinctCycleLengths.V2.TwoState.Hull
