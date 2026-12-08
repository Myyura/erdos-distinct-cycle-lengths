module
public import DistinctCycleLengths.RateTest
public import DistinctCycleLengths.RateConstraintCount
public import DistinctCycleLengths.PackingGeomEvents
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The binary-rank test implies the quantitative incidence sparsity used
in the intersection estimate, for both the early and the fallback lists. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh
open Finset EarCount PackingGeom
open scoped Classical
noncomputable section
variable {u v : ℕ}

theorem binaryRank_equiv {I J E : Type*} [DecidableEq E] (s : I → Finset E) (e : J ≃ I) :
    binaryRank (s ∘ e) = binaryRank s := by
  simp only [binaryRank,Function.comp_apply]
  apply congrArg (fun t : Set (E → ZMod 2) => Module.finrank (ZMod 2) (Submodule.span (ZMod 2) t))
  exact e.surjective.range_comp (fun i => chi (s i))

private theorem cycle_rank_log_bound (G : Edges u v) (S : Finset ↥(cycles G))
    (hS : 0 < S.card) :
    Real.log S.card ≤ binaryRank (fun i : S => i.val.val)*Real.log 2 ∧
      1 ≤ binaryRank (fun i : S => i.val.val) := by
  let r := binaryRank (fun i : S => i.val.val)
  have bound : S.card < 2^r := by
    simpa using binary_card_bound (fun i : S => i.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) (fun i => ((Subdivision.cycleSet_iff G i.val.val).mp (mem_filter.mp i.val.property).2).1.1)
  have cmp : (S.card:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast bound.le
  have ln := Real.log_le_log (by exact_mod_cast hS) cmp
  rw [Real.log_pow] at ln
  refine ⟨ln,?_⟩
  by_contra! z
  have rz : r=0 := by change binaryRank (fun i : S => i.val.val)=0; omega
  rw [rz,pow_zero] at bound; omega

private theorem sparse_from_log {x a k c m : ℝ} (m0 : 0 ≤ m) (k0 : 0 < k)
    (big : k ≤ x) (count : c*x*Real.log 2 ≤ m*Real.log k)
    (rank : Real.log x ≤ a*Real.log 2) : c*x ≤ m*a := by
  have lk := Real.log_le_log k0 big
  have z := mul_le_mul_of_nonneg_left (lk.trans rank) m0
  apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  linarith only [count,z]

theorem sparse_of_rateTest (G : Edges u v) (k c m small count rankCut : ℝ)
    (k0 : 0 < k) (c0 : 0 ≤ c) (m0 : 0 ≤ m)
    (test : RateTest G small count rankCut)
    (short : c*k ≤ m) (medium : c*(max small count)*Real.log 2 ≤ m*Real.log k)
    (large : c*(cycles G).card ≤ m*rankCut) (S : Finset ↥(cycles G)) :
    c*S.card ≤ m*binaryRank (fun i : S => i.val.val) := by
  by_cases empty : S.card=0
  · simp [empty,mul_nonneg m0]
  have pos := Nat.pos_of_ne_zero empty
  have z := cycle_rank_log_bound G S pos
  let r := binaryRank (fun i : S => i.val.val)
  have countAll : (S.card:ℝ) ≤ (cycles G).card := by exact_mod_cast (by simpa using card_le_univ S : S.card ≤ (cycles G).card)
  by_cases smallA : (S.card:ℝ) ≤ k
  · exact (mul_le_mul_of_nonneg_left smallA c0).trans
      (short.trans (le_mul_of_one_le_right m0 (by exact_mod_cast z.2)))
  by_cases low : (r:ℝ) ≤ rankCut
  · have size : (S.card:ℝ) ≤ max small count := by
      rcases test with smallBlock | smallRank
      · exact (countAll.trans smallBlock).trans (le_max_left _ _)
      · let eq := (Fintype.equivFin S).symm
        let equ : Fin S.card ≃ S := (finCongr (Fintype.card_coe S).symm).trans eq
        let pick (i : Fin S.card) := (equ i).val
        have inj : Function.Injective pick := Subtype.val_injective.comp equ.injective
        have rk : binaryRank (fun i => (pick i).val) = r := binaryRank_equiv (fun i : S => i.val.val) equ
        have := smallRank pick inj (by rw [rk]; exact low)
        exact this.le.trans (le_max_right _ _)
    apply sparse_from_log m0 k0 (le_of_not_ge smallA) _ z.1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size c0) (Real.log_nonneg (by norm_num))).trans medium
  · exact (mul_le_mul_of_nonneg_left countAll c0).trans (large.trans (mul_le_mul_of_nonneg_left (le_of_not_ge low) m0))

theorem sparse_of_cycle_count (G : Edges u v) (g c m : ℝ) (g0 : 0 < g) (c0 : 0 ≤ c) (m0 : 0 ≤ m)
    (short : c*g ≤ m) (many : c*(cycles G).card*Real.log 2 ≤ m*Real.log g) (S : Finset ↥(cycles G)) :
    c*S.card ≤ m*binaryRank (fun i : S => i.val.val) := by
  apply sparse_of_rateTest G g c m (cycles G).card (cycles G).card ((c*(cycles G).card)/m) g0 c0 m0
    (Or.inl le_rfl) short (by simpa using many)
  by_cases zero : m=0
  · rw [zero] at short ⊢
    have : c=0 := by by_contra ne; exact (not_lt_of_ge short) (mul_pos (lt_of_le_of_ne c0 (Ne.symm ne)) g0)
    simp [this]
  · field_simp [zero]; linarith

end
end DistinctCycleLengths.Mesh
