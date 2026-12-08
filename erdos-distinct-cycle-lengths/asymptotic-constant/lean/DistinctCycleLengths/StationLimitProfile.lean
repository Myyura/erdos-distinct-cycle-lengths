module
public import DistinctCycleLengths.StructureThresholds
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Threshold coordinates for the station-count and rank-weighted measures.
Finite threshold rectangles suffice for the two successive limits in Lemma 4.9. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Filter Finset
open scoped Topology Classical

/-- Station mass with v>V,p>h and component rank mass with v≤V,q>h. -/
structure ThresholdProfile where
  high : ℕ → ℕ → ℝ
  rank : ℕ → ℕ → ℝ

namespace ThresholdProfile

structure Bounded (s : ThresholdProfile) (M : ℝ) : Prop where
  high_range : ∀ V h, s.high V h ∈ Set.Icc 0 M
  rank_range : ∀ V h, s.rank V h ∈ Set.Icc 0 M
  high_v : ∀ h, Antitone (fun V => s.high V h)
  high_p : ∀ V, Antitone (s.high V)
  rank_v : ∀ h, Monotone (fun V => s.rank V h)
  rank_q : ∀ V, Antitone (s.rank V)
  rectangle : ∀ V W h, V ≤ W →
    s.rank W h ≤ s.rank V h + (s.rank W 0 - s.rank V 0)

structure Converges (s : ℕ → ThresholdProfile) (l : ThresholdProfile) : Prop where
  high : ∀ V h, Tendsto (fun n => (s n).high V h) atTop (𝓝 (l.high V h))
  rank : ∀ V h, Tendsto (fun n => (s n).rank V h) atTop (𝓝 (l.rank V h))

/-- A common subsequence for both measures and every integer rectangle. -/
theorem extract {s : ℕ → ThresholdProfile} {M : ℝ} (bd : ∀ n, (s n).Bounded M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l, l.Bounded M ∧ Converges (s ∘ φ) l := by
  let f (n : ℕ) (a : Bool) (V h : ℕ) : Set.Icc (0:ℝ) M := match a with
    | false => ⟨(s n).high V h,(bd n).high_range V h⟩
    | true => ⟨(s n).rank V h,(bd n).rank_range V h⟩
  obtain ⟨g,φ,mono,conv⟩ := CompactSpace.tendsto_subseq f
  have cv (a : Bool) (V h : ℕ) : Tendsto (fun n => (f (φ n) a V h).val)
      atTop (𝓝 ((g a V h).val)) := continuous_subtype_val.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv a) V) h)
  let l : ThresholdProfile := ⟨fun V h => (g false V h).val,fun V h => (g true V h).val⟩
  have c : Converges (s ∘ φ) l := ⟨cv false, cv true⟩
  refine ⟨φ,mono,l,⟨fun V h => (g false V h).property,fun V h => (g true V h).property,
    ?_,?_,?_,?_,?_⟩,c⟩
  · intro h V W H
    exact le_of_tendsto_of_tendsto' (c.high W h) (c.high V h) (fun n => (bd (φ n)).high_v h H)
  · intro V h k H
    exact le_of_tendsto_of_tendsto' (c.high V k) (c.high V h) (fun n => (bd (φ n)).high_p V H)
  · intro h V W H
    exact le_of_tendsto_of_tendsto' (c.rank V h) (c.rank W h) (fun n => (bd (φ n)).rank_v h H)
  · intro V h k H
    exact le_of_tendsto_of_tendsto' (c.rank V k) (c.rank V h) (fun n => (bd (φ n)).rank_q V H)
  · intro V W h H
    exact le_of_tendsto_of_tendsto' (c.rank W h)
      ((c.rank V h).add ((c.rank W 0).sub (c.rank V 0))) (fun n => (bd (φ n)).rectangle V W h H)

/-- The survival function of the terminal path count at v=∞. -/
def infiniteStation (l : ThresholdProfile) (h : ℕ) : ℝ := ⨅ V, l.high V h

theorem high_at_infinity {l : ThresholdProfile} {M : ℝ} (bd : l.Bounded M) (h : ℕ) :
    Tendsto (fun V => l.high V h) atTop (𝓝 (l.infiniteStation h)) :=
  tendsto_atTop_ciInf (bd.high_v h) ⟨0,fun _ ⟨V,hV⟩ => hV ▸ (bd.high_range V h).1⟩

theorem infinite_first_moment {s : ℕ → ThresholdProfile} {l : ThresholdProfile} {M A : ℝ}
    (conv : Converges s l) (bd : l.Bounded M)
    (moment : ∀ n h V, 2 ≤ h → h ≤ V → ∑ p ∈ range h, (s n).high V p ≤ A) :
    Summable l.infiniteStation ∧ (∑' p,l.infiniteStation p) ≤ A ∧ Antitone l.infiniteStation := by
  have positive (h) : 0 ≤ l.infiniteStation h :=
    ge_of_tendsto' (high_at_infinity bd h) (fun V => (bd.high_range V h).1)
  have ant : Antitone l.infiniteStation := fun h k H => le_of_tendsto_of_tendsto'
    (high_at_infinity bd k) (high_at_infinity bd h) (fun V => bd.high_p V H)
  have bound (h : ℕ) : ∑ p ∈ range h,l.infiniteStation p ≤ A := by
    let H := max h 2
    have extend : ∑ p ∈ range h,l.infiniteStation p ≤ ∑ p ∈ range H,l.infiniteStation p :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left ..)) (fun p _ _ => positive p)
    apply extend.trans
    apply le_of_tendsto (tendsto_finsetSum (range H) fun p _ => high_at_infinity bd p)
    filter_upwards [eventually_ge_atTop H] with V hv
    exact le_of_tendsto' (tendsto_finsetSum (range H) fun p _ => conv.high V p)
      (fun n => moment n H V (le_max_right ..) hv)
  have sm := summable_of_sum_range_le positive bound
  exact ⟨sm,le_of_tendsto' sm.hasSum.tendsto_sum_nat bound,ant⟩

/-- Vanishing rank tail on every fixed finite-v strip implies a uniform
bound over all finite-v cutoffs in the limit profile. -/
theorem uniform_finite_rank {l : ThresholdProfile} {M : ℝ} (bd : l.Bounded M)
    (tight : ∀ V, Tendsto (l.rank V) atTop (𝓝 0)) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ h : ℕ in atTop, ∀ V, l.rank V h < η := by
  let T := ⨆ V, l.rank V 0
  have bdd : BddAbove (Set.range (fun V => l.rank V 0)) := ⟨M,fun _ ⟨V,hV⟩ => hV ▸ (bd.rank_range V 0).2⟩
  have tend : Tendsto (fun V => l.rank V 0) atTop (𝓝 T) := tendsto_atTop_ciSup (bd.rank_v 0) bdd
  obtain ⟨V,hV⟩ := (tend.eventually_const_lt (show T-η/2 < T by linarith)).exists
  filter_upwards [(tight V).eventually_lt_const (show 0 < η/2 by linarith)] with h hh
  intro W
  rcases le_total W V with small|big
  · exact ((bd.rank_v h small).trans_lt hh).trans (by linarith)
  · have upper : l.rank W 0 ≤ T := le_ciSup bdd W
    linarith only [bd.rectangle V W h big,hV,hh,upper]

end ThresholdProfile
end DistinctCycleLengths.Stations
