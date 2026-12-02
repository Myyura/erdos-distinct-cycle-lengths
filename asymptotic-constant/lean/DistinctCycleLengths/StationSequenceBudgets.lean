module
public import DistinctCycleLengths.StationMomentRows

/-! Subsequence and simultaneous small costs for the station packet
construction on actual metric graph families. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Filter Mesh Mesh.EarCount MeasureTheory MetricFamily Mesh.Subdivision RigidApex MetricTrees TwoTrees
open scoped Topology Classical

theorem TreeRow.path_rank_bound {m n : ℕ} {G : Edges m n} (r : TreeRow G)
    (i : Fin r.stationCount) : (terminalPaths r.station i).card ≤ 2^(r.stationRank i) := by
  let e := Equiv.refl (Fin (r.privateEdges i))
  let j := Fintype.equivFin (External (Fin (r.privateVertices i)))
  let A := labelled e j (r.station i)
  let P := pathSets A (j (.inl false)) (j (.inl true))
  let source := terminalPaths r.station i
  let mapping : ↥source ≃ ↥P := e.finsetCongr.subtypeEquiv (fun s => by
    change s ∈ source ↔ s.map e.toEmbedding ∈ P
    simp only [source,terminalPaths,P,pathSets,mem_filter,mem_univ,true_and,A,path_relabel])
  have cardEq : source.card=P.card := by simpa using Fintype.card_congr mapping
  have conn : spans A univ := by
    refine ⟨⟨j (.inl false),trivial⟩,?_⟩
    intro c agree x _ y _
    obtain ⟨a,rfl⟩ := j.surjective x
    obtain ⟨b,rfl⟩ := j.surjective y
    apply (r.networkConnected i).2 (c ∘ j) _ a trivial b trivial
    intro f _ _ _
    exact agree f (mem_univ _) trivial trivial
  change source.card ≤ _
  rw [cardEq]
  simpa [P,External,TreeRow.stationRank,add_comm] using
    terminal_paths_le_pow A conn (j (.inl false)) (j (.inl true))

def Row.largePathRank {m n : ℕ} {G : Edges m n} (r : Row G) (p : ℕ) : ℕ := match r with
  | .background _ => 0
  | .stations s => ∑ i,if p<(terminalPaths s.station i).card then s.stationRank i else 0

theorem Row.large_path_tail {m n : ℕ} {G : Edges m n} (r : Row G) {p H : ℕ}
    (large : 2^H ≤ p) : r.largePathRank p ≤ r.rankTail H := by
  cases r with
  | background _ => rfl
  | stations s =>
    apply sum_le_sum
    intro i _
    by_cases more : p<(terminalPaths s.station i).card
    · have high : H<s.stationRank i := by
        by_contra! small
        have u := (s.path_rank_bound i).trans (Nat.pow_le_pow_right (show 0<2 by decide) small)
        omega
      simp [more,high]
    · simp [more]

def Decoration.largePathRank {I : Type*} [Fintype I] {F : MetricFamily I}
    (d : Decoration F) (p : ℕ) : ℝ :=
  ∑ i,((d.row i).largePathRank p:ℝ)*(F.law i).real Set.univ

theorem Decoration.large_path_tail {I : Type*} [Fintype I] {F : MetricFamily I}
    (d : Decoration F) {p H : ℕ} (large : 2^H ≤ p) : d.largePathRank p ≤ d.stationTail H :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((d.row i).large_path_tail large)) measureReal_nonneg)

open Exhaustion

/-- The cutoff V is allowed to grow with k. The common subsequence is
independent of all three accuracy parameters, and works for nondiscrete laws. -/
theorem sequence_budgets (S : ℕ → Decorated) (tight : Tight S)
    {R M : ℝ} (bud : ∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε δ η : ℝ, 0 < ε → 0 < δ → 0 < η →
      ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∃ V : ℕ, k ≤ V ∧ 2^H ≤ ⌊ε*k⌋₊ ∧ 2^H ≤ ⌊δ*(k:ℝ)^2⌋₊ ∧ ∀ᶠ j : ℕ in atTop,
        let d := (S (φ j)).data
        (∑ i,((d.row i).atom.clipped V k:ℝ)*((S (φ j)).carrier.model.law i).real Set.univ) ≤ 3*M+2*R+6 ∧
        (k:ℝ)*d.thresholds.high V ⌊ε*k⌋₊ < η ∧ d.thresholds.rank V ⌊δ*(k:ℝ)^2⌋₊ < η ∧
        d.largePathRank ⌊ε*k⌋₊ ≤ η ∧ d.stationTail H ≤ η ∧ d.backgroundTail ⌊δ*(k:ℝ)^2⌋₊ ≤ η := by
  let s (n : ℕ) := (S n).data.thresholds
  have bd (n : ℕ) : (s n).Bounded (2*R) := (S n).data.thresholds_bound (bud n).2.1
  have moment n h V (h2 : 2≤h) (hs : h≤V) : (∑ p ∈ range h,(s n).high V p) ≤ 3*M+2*R+6 := by
    have est := (S n).data.station_moment (S n).carrier.adm (bud n).1 h2 hs
    change _ ≤ 3*(S n).carrier.cost+2*(S n).carrier.rank+6 at est
    exact est.trans (by linarith only [(bud n).2.1,(bud n).2.2])
  have finiteRank V η (hp : 0<η) :
      ∀ᶠ h : ℕ in atTop, ∀ᶠ n : ℕ in atTop,(s n).rank V h ≤ η := by
    obtain ⟨H,ht⟩ := tight (η/2) (by linarith)
    filter_upwards [eventually_ge_atTop (2^(2*(V*(H+1))))] with h hh
    filter_upwards [ht H le_rfl] with n ht
    exact ((S n).data.finite_rank_bound (S n).carrier.adm hh).trans (by linarith only [ht.1])
  obtain ⟨φ,mφ,cuts⟩ := ThresholdProfile.cutoffs bd moment finiteRank
  refine ⟨φ,mφ,?_⟩
  intro ε δ η ep dp hp
  obtain ⟨H,ht⟩ := tight η hp
  have bigp : Tendsto (fun k : ℕ => ⌊ε*(k:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ep)
  have bigq : Tendsto (fun k : ℕ => ⌊δ*(k:ℝ)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (((tendsto_pow_atTop (by decide : 2≠0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop dp)
  refine ⟨H,?_⟩
  filter_upwards [cuts ε δ η ep dp hp,bigp.eventually_ge_atTop (2^H),bigq.eventually_ge_atTop (max H (2^H))] with k cutoff ph qh
  obtain ⟨V,kv,late⟩ := cutoff
  refine ⟨V,kv,ph,(le_max_right ..).trans qh,?_⟩
  filter_upwards [late,mφ.tendsto_atTop.eventually (ht H le_rfl),mφ.tendsto_atTop.eventually (ht _ ((le_max_left ..).trans qh))] with n profile hs hb
  refine ⟨?_,profile.2.1,profile.2.2,((S (φ n)).data.large_path_tail ph).trans hs.1,hs.1,hb.2⟩
  rw [← Decoration.clip_thresholds]
  exact profile.1

end DistinctCycleLengths.Stations
