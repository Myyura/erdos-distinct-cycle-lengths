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

namespace Deletion

/-- The mixed step on actual edge-deleted graphs. The local geometric
charge estimate is supplied for a positive reference on retained pairs. -/
theorem mixed_physical_weights (hm : 2 ≤ m) (v : ∀ d, Child G d → ℝ)
    (bounded : ∀ d t, 0 ≤ v d t ∧ v d t ≤ 1/2)
    (unit : ∀ d (e : Survives d), (∑ t, if e ∈ t.val then v d t else 0) = 1)
    (characters : ∀ d (χ : Finset (Survives d) → ZMod 2),
      Character (erased G d) χ → NontrivialCharacter (erased G d) χ →
      1 ≤ ∑ t : Child G d, if χ t.val ≠ 0 then v d t else 0)
    (children : ∀ d, (3398/1557 : ℝ) * ((m : ℝ) - n) ≤ ∑ t, entropyValue (v d t))
    (R : Fin m → Actual G → ℝ) (href : ∀ d c, d ∉ c.val → 0 < R d c)
    (charges : (3398/1557 : ℝ) * n - entropySlope * (33/25) ≤
      entropySlope * referenceGain G (fun d => extend G d (v d)) R) :
    ∃ w : Actual G → ℝ, (∀ c, 0 ≤ w c ∧ w c ≤ 1/2) ∧
      (∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1) ∧
      (∀ χ, Character G χ → NontrivialCharacter G χ →
        1 ≤ ∑ c : Actual G, if χ c.val ≠ 0 then w c else 0) ∧
      (3398/1557 : ℝ) * ((m : ℝ) - n + 1) < ∑ c, entropyValue (w c) := by
  let u (d) := extend G d (v d)
  have pos (d c) : 0 ≤ u d c := by
    unfold u extend
    split
    · exact (bounded ..).1
    · rfl
  have cap (d c) : u d c ≤ 1/2 := by
    unfold u extend
    split
    · exact (bounded ..).2
    · norm_num
  have zero (d c) (inside : d ∈ c.val) : u d c = 0 := by simp [u,extend,inside]
  have loads (d e : Fin m) (ne : d ≠ e) : (∑ c, if e ∈ c.val then u d c else 0) = 1 := by
    have transfer := total G d (v d) (fun c x => if e ∈ c.val then x else 0) (by simp)
    change (∑ c, if e ∈ c.val then extend G d (v d) c else 0) = 1
    rw [transfer, ←unit d ⟨e,ne.symm⟩]
    apply sum_congr rfl
    intro t _
    have eq : e ∈ ((map G d t).val).val ↔ (⟨e,ne.symm⟩ : Survives d) ∈ t.val :=
      mem_map' (f:=Function.Embedding.subtype _) (a:=⟨e,ne.symm⟩)
    simp [eq]
  have score (d) : (3398/1557 : ℝ) * ((m : ℝ) - n) ≤ ∑ c, entropyValue (u d c) := by
    rw [show (∑ c,entropyValue (u d c)) = _ from
      total G d (v d) (fun _ w => entropyValue w) (by simp [entropyValue])]
    exact children d
  have dp : 0 < (m : ℝ) - 1 := by exact_mod_cast (by omega : 0 < (m : ℤ) - 1)
  refine ⟨deletionMean G u, fun c => ⟨div_nonneg (sum_nonneg fun d _ => pos d c) dp.le,
    deletion_half G u hm zero cap c⟩, deletion_load G u hm zero loads,
    retained_characters G hm v unit characters, ?_⟩
  have reserve := mixed_reference_score G u R hm pos zero href score charges
  have gain : 0 < (∑ c, entropyValue (deletionMean G u c)) -
      (3398/1557 : ℝ) * ((m : ℝ) - n + 1) :=
    pos_of_mul_pos_right (lt_trans (by norm_num) reserve) dp.le
  linarith only [gain]

end Deletion

end
end DistinctCycleLengths.V2.TwoState.Hull
