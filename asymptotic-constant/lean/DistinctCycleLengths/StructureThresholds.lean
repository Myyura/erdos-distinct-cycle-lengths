module
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! The simultaneous diagonal threshold in the proof of the structural
subsequence lemma, for any finite list of bounded measures on ℕ.
Reindexing the subsequence makes its truncation threshold exactly n. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Filter
open scoped Topology Classical

/-- The mass of the common truncated tails is small uniformly over both the
subsequence and the finite list of measures. The untruncated sequence
may lose mass at infinity. -/
theorem tight_below_threshold {I : Type*} [Fintype I] (f : ℕ → I → ℕ → ℝ) {M : ℝ}
    (hn : ∀ n i k, 0 ≤ f n i k) (hb : ∀ n i k, ∑ j ∈ range k, f n i j ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : I → ℕ → ℝ), StrictMono φ ∧
      (∀ i k, Tendsto (fun n => f (φ n) i k) atTop (𝓝 (g i k))) ∧
      (∀ i, Summable (g i)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ n i, (∑ k ∈ Ico H n, f (φ n) i k) ≤ ε) := by
  classical
  have bound (n i k) : f n i k ≤ M :=
    (single_le_sum (s := range (k+1)) (f := f n i) (fun j _ => hn n i j)
      (mem_range.mpr (Nat.lt_succ_self k))).trans (hb n i _)
  let F (j : ℕ) (i : I) (k : ℕ) : Set.Icc (0:ℝ) M := ⟨f j i k,hn j i k,bound j i k⟩
  obtain ⟨g,ψ,monoψ,conv⟩ := CompactSpace.tendsto_subseq F
  have ck (i : I) (k : ℕ) :
      Tendsto (fun j => f (ψ j) i k) atTop (𝓝 ((g i k).val)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv i) k)
  have summ (i : I) : Summable (fun k => (g i k).val) := by
    apply summable_of_sum_range_le (fun k => (g i k).property.1) (c := M)
    intro k
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum (range k) (fun j _ => ck i j))
      tendsto_const_nhds (fun n => hb (ψ n) i k)
  let err (n : ℕ) (k : ℕ) (i : I) := ∑ j ∈ range n, |f (ψ k) i j - (g i j).val|
  have approx (n : ℕ) : ∀ᶠ k in atTop, ∀ i, err n k i < 1/((n:ℝ)+1) := by
    apply eventually_all.mpr
    intro i
    have hc (j) : Tendsto (fun k => |f (ψ k) i j - (g i j).val|) atTop (𝓝 0) := by
      simpa using ((ck i j).sub_const ((g i j).val)).abs
    have he : Tendsto (fun k => err n k i) atTop (𝓝 0) := by
      simpa [err] using tendsto_finsetSum (range n) (fun j _ => hc j)
    exact he.eventually_lt_const (by positivity)
  obtain ⟨τ,monoτ,near⟩ := extraction_forall_of_eventually approx
  refine ⟨ψ ∘ τ,fun i k => (g i k).val,monoψ.comp monoτ,
    fun i k => (ck i k).comp monoτ.tendsto_atTop,summ,?_⟩
  intro ε hp
  have event : ∀ᶠ h : ℕ in atTop, ∀ i, (∑' j, (g i j).val) - ε/2 <
      ∑ j ∈ range h,(g i j).val := by
    apply eventually_all.mpr
    intro i
    exact (summ i).hasSum.tendsto_sum_nat.eventually_const_lt (by linarith)
  obtain ⟨Hlarge,large⟩ := eventually_atTop.mp event
  let H := max Hlarge (⌈2/ε⌉₊)
  refine ⟨H,?_⟩
  intro n i
  by_cases hh : H ≤ n
  · have zero : 0 < (n:ℝ)+1 := by positivity
    have nlarge : 2/ε ≤ (n:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hh))
    have nbound : 1/((n:ℝ)+1) ≤ ε/2 := by
      rw [div_le_iff₀ zero]
      nlinarith only [(div_le_iff₀ hp).mp nlarge,hp]
    have massG : ∑ j ∈ range n,(g i j).val ≤ ∑' j,(g i j).val :=
      (summ i).sum_le_tsum _ (fun j _ => (g i j).property.1)
    have headMass := large H (le_max_left ..) i
    have tail := sum_range_add_sum_Ico (fun j => (g i j).val) hh
    have absTail : ∑ j ∈ Ico H n, |f (ψ (τ n)) i j-(g i j).val| ≤ err n (τ n) i :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
        (fun _ _ _ => abs_nonneg _)
    have est : (∑ j ∈ Ico H n, f (ψ (τ n)) i j) ≤
        ∑ j ∈ Ico H n, ((g i j).val+|f (ψ (τ n)) i j-(g i j).val|) :=
      sum_le_sum (fun j _ => by linarith only [le_abs_self (f (ψ (τ n)) i j-(g i j).val)])
    rw [sum_add_distrib] at est
    change (∑ j ∈ Ico H n, f (ψ (τ n)) i j) ≤ ε
    linarith only [headMass,tail,massG,est,absTail,near n i,nbound]
  · simp [Ico_eq_empty_of_le (le_of_not_ge hh),hp.le]

end DistinctCycleLengths.Structure
