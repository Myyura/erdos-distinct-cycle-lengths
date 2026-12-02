module
public import DistinctCycleLengths.StructureOpeningBills
public import DistinctCycleLengths.StructureEscaping

/-! The second threshold is selected simultaneously for the source
station and subtree rank inventory. On a square subsequence K=U² the
two rigid-node costs have the same order, and every surviving source
owner lies in the controlled rank interval. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory Mesh Exhaustion Stations
open scoped Classical Topology
noncomputable section

theorem second_threshold_witness (S : ℕ→Family) (rk rigid : ∀j,RankInventory (S j)) {R V A : ℝ}
    (ap : 0≤A) (small : ∀ j : ℕ,(j:ℝ)*(∑ i,((S j).model.law i).real Set.univ)≤R)
    (bounded : ∀ j, (∑ a,(rk j).mass a) ≤ V ∧ (∑ a,(rigid j).mass a) ≤ V)
    (opening : ∀ j U : ℕ,4≤U → Opening (rk j) (rigid j) (U^2) U A) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ H : ℕ→Decorated,
      (∀ j,∃ (U : ℕ) (hu : 4≤U),H j=(opening (φ j) U hu).result) ∧
      (∀ ε : ℝ,0<ε → ∃h,∀j,returnedTail (H j) h≤ε) ∧
      (∀ j,(H j).carrier.cycles≤(S (φ j)).cycles ∧ (H j).carrier.rank≤(S (φ j)).rank ∧
        (H j).carrier.cost≤(S (φ j)).cost) ∧
      ∀ ε : ℝ,0<ε → ∀ᶠ j : ℕ in atTop,(S (φ j)).rank-(H j).carrier.rank≤ε := by
  let f (j : ℕ) (_ : Unit) (t : ℕ) := (rk j).hist t
  obtain ⟨ψ,_,mono,_,_,tight⟩ := tight_below_threshold f
    (fun j _ t => ((rk j).hist_bound t).1) (fun j _ t => ((rk j).hist_bound t).2.trans (bounded j).1)
  let U (j : ℕ) := j+4
  let N (j : ℕ) := (U j)^2+1
  have um : StrictMono U := fun _ _ le => Nat.add_lt_add_right le _
  have nm : StrictMono N := by
    intro i j le; dsimp [N]; exact Nat.add_lt_add_right (Nat.pow_lt_pow_left (um le) (by decide)) _
  let φ := ψ ∘ N
  let o (j) := opening (φ j) (U j) (by dsimp [U]; omega)
  refine ⟨φ,mono.comp nm,fun j => (o j).result,fun j => ⟨U j,by dsimp [U]; omega,rfl⟩,?_,fun j => ⟨(o j).capacity,(o j).rank,(o j).cost⟩,?_⟩
  · intro ε ep
    obtain ⟨h,low⟩ := tight ε ep
    refine ⟨h,?_⟩; intro j
    rw [returned_inventory_tail]
    have cap := low (N j) ()
    have inc : Ico (h+1) (N j) ⊆ Ico h (N j) := fun _ ha => mem_Ico.mpr
      ⟨Nat.le_of_succ_le (mem_Ico.mp ha).1,(mem_Ico.mp ha).2⟩
    exact ((rk (φ j)).split_tail (returnedInventory (o j).result) (o j).owner _ _ (o j).below
      (o j).retained (o j).bill).trans ((sum_le_sum_of_subset_of_nonneg inc
        (fun t _ _ => ((rk (φ j)).hist_bound t).1)).trans cap)
  · intro ε ep
    have ugo : Tendsto (fun j => (U j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp um.tendsto_atTop
    have pay : Tendsto (fun j => A*(R+4*V)/(U j:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ugo
    filter_upwards [pay.eventually_lt_const ep] with j le
    have four : 4≤U j := by dsimp [U]; omega
    have toN : U j≤N j := by dsimp [N]; nlinarith
    have toφ : U j≤φ j := toN.trans (mono.id_le (N j))
    exact (opening_loss (o j) (by omega) toφ ap (small (φ j)) (bounded _).1 (bounded _).2).trans le.le

theorem second_threshold (S : ℕ→Family) (rk rigid : ∀j,RankInventory (S j)) {R V A : ℝ}
    (ap : 0≤A) (small : ∀ j : ℕ,(j:ℝ)*(∑ i,((S j).model.law i).real Set.univ)≤R)
    (bounded : ∀ j, (∑ a,(rk j).mass a) ≤ V ∧ (∑ a,(rigid j).mass a) ≤ V)
    (opening : ∀ j U : ℕ,4≤U → Nonempty (Opening (rk j) (rigid j) (U^2) U A)) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ H : ℕ→Decorated,Tight H ∧
      (∀ j,(H j).carrier.cycles≤(S (φ j)).cycles ∧ (H j).carrier.rank≤(S (φ j)).rank ∧
        (H j).carrier.cost≤(S (φ j)).cost) ∧
      ∀ ε : ℝ,0<ε → ∀ᶠ j : ℕ in atTop,(S (φ j)).rank-(H j).carrier.rank≤ε := by
  obtain ⟨φ,mono,H,_,tight,bounds,lost⟩ := second_threshold_witness S rk rigid ap small bounded (fun j U hu => (opening j U hu).some)
  exact ⟨φ,mono,H,tight_of_returned tight,bounds,lost⟩

end
end DistinctCycleLengths.Structure
