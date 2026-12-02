module
public import DistinctCycleLengths.StationGroupBounds
public import DistinctCycleLengths.StationFamilies
public import DistinctCycleLengths.StationInternalCycles

/-! The whole-group cycle bound and the low-binary-rank test for ordinary
station packets, uniformly over their graphs, for every sufficiently
large mesh denominator. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Filter TwoTrees Mesh Mesh.EarCount Mesh.Subdivision RigidApex
open scoped Classical Topology
noncomputable section
variable {A V I : Type*} {B W : I → Type*}
variable [Fintype A] [Fintype V] [Fintype I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable [DecidableEq A] [DecidableEq V] [DecidableEq I] [∀ i,DecidableEq (B i)] [∀ i,DecidableEq (W i)]
variable (tree : A → V × V) (site : I → V)
variable (station : (i : I) → B i → External (W i) × External (W i))

omit [DecidableEq A] in
private theorem count_real {J : Type*} [Fintype J] (s : J → Finset (OutE A B)) (inj : Function.Injective s)
    (actual : ∀ j, Circuit (collapsed tree site station) (s j)) (forest : Forest tree) :
    let P := ∑ i,(available station s i).card
    (Fintype.card J:ℝ) ≤ (∑ i, ((allCycles (station i)).card:ℝ))+1+P+(P.choose 2:ℕ) := by
  have h := family_count tree site station forest s inj actual
  push_cast
  exact_mod_cast (show _ from h.trans_eq (by omega))

omit [∀ i,Fintype (W i)] [DecidableEq I] [∀ i,DecidableEq (B i)] in
private theorem real_internal {k : ℕ} {ε : ℝ} (ep : 0≤ε)
    (qmax : ∀ i,(allCycles (station i)).card ≤ (terminalPaths station i).card.choose 2)
    (rows : ∀ i, ((terminalPaths station i).card:ℝ) ≤ ε*k) (sum : (∑ i,(terminalPaths station i).card) ≤ k) :
    (∑ i,((allCycles (station i)).card:ℝ)) ≤ ε*(k:ℝ)^2/2 :=
  internal_budget _ _ qmax rows (by exact_mod_cast sum) ep (Nat.cast_nonneg _)

omit [DecidableEq A] in
theorem packet_count (forest : Forest tree) {k : ℕ} {ε : ℝ} (large : 8≤(k:ℝ)) (ep : 0≤ε) (em : ε≤1/4)
    (qmax : ∀ i,(allCycles (station i)).card ≤ (terminalPaths station i).card.choose 2)
    (rows : ∀ i, ((terminalPaths station i).card:ℝ) ≤ ε*k) (sum : (∑ i,(terminalPaths station i).card) ≤ k) :
    (allCycles (collapsed tree site station)).card ≤ k^2 := by
  let G := collapsed tree site station
  let J := ↥(allCycles G)
  let s (j : J) := j.val
  have real (j : J) : Circuit G (s j) := (abstract_circuit_iff ..).mpr (mem_filter.mp j.property).2
  let P := ∑ i,(available station s i).card
  have ct := count_real tree site station s Subtype.val_injective real forest
  have q := real_internal station ep qmax rows sum
  have bound : P≤k := (sum_le_sum (fun i _ => available_le_paths station s i)).trans sum
  rw [← Fintype.card_coe]
  exact total_packet_bound large em q bound ct

theorem packet_low_rank {R c : ℝ} (rp : 0<R) (cp : 0<c) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1/4 ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (tree : A → V × V) (site : I → V)
        (station : (i : I) → B i → External (W i) × External (W i)), Forest tree →
      (∀ i,(allCycles (station i)).card ≤ (terminalPaths station i).card.choose 2) →
      (∀ i, ((terminalPaths station i).card:ℝ) ≤ ε*k) → (∑ i,(terminalPaths station i).card) ≤ k →
      ∀ {n : ℕ} (s : Fin n → Finset (OutE A B)), Function.Injective s →
      (∀ j, Circuit (collapsed tree site station) (s j)) →
      (binaryRank s:ℝ) ≤ R*Real.log k → (n:ℝ)<c*(k:ℝ)^2 := by
  obtain ⟨ε,ep,em,good⟩ := low_rank_thresholds rp cp
  refine ⟨ε,ep,em,?_⟩
  filter_upwards [good] with k hk tree site station forest qmax rows total n s inj actual rank
  obtain ⟨d,ds,dc⟩ := inventory_rank tree site station s actual
  let p (i : I) := (available station s i).card
  have paths (i) : (p i:ℝ) ≤ ε*k := (Nat.cast_le.mpr (available_le_paths station s i)).trans (rows i)
  have mass := projected_path_mass p d hk.1 ep.le (by exact_mod_cast ds) rank paths dc
  have all := count_real tree site station s inj actual forest
  simp only [Fintype.card_fin] at all
  apply hk.2 (real_internal station ep.le qmax rows total) rank _ all
  simpa only [Nat.cast_sum,p] using mass

end
end DistinctCycleLengths.Stations
