module
public import DistinctCycleLengths.OpeningRankTight

/-! In every selected source row, the conversion either keeps the
block as background or uses an actual collection of disjoint edge
groups. The two uniform rank tails use the same subsequence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Poisson Exhaustion Stations
open scoped Classical Topology

def SampleOpening (F : Family) (b : F.Blocks) (D : Decorated) : Prop :=
  ∃ cut : ℕ,∃ p : ∀i,RowOpening ((escapingBlocks F cut).model.graph i),
    D=(savedBlocks F b cut).join (OpenAssembly.assembled (escapingBlocks F cut) p)

theorem sequence_opening (graphs : GraphOpenings) {κ R : ℝ} (kp : 0<κ)
    (S : ℕ→Family) (blocks : ∀j,(S j).Blocks) (bound : ∀j,(S j).rank≤R)
    (quadratic : ∀j i,((S j).count i:ℝ)≤κ*((S j).blockRank i:ℝ)^2) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∃ H : ℕ→Decorated,UniformRank H ∧
      (∀j,SampleOpening (S (φ j)) (blocks _) (H j)) ∧
      (∀j,(H j).carrier.cycles≤(S (φ j)).cycles ∧ (H j).carrier.rank≤(S (φ j)).rank ∧ (H j).carrier.cost≤(S (φ j)).cost) ∧
      ∀ ε : ℝ,0<ε → ∀ᶠ j : ℕ in atTop,(S (φ j)).rank-(H j).carrier.rank≤ε := by
  obtain ⟨φ,mono,low⟩ := first_rank_selection S blocks bound
  let E j := escapingBlocks (S (φ j)) j
  let T j := savedBlocks (S (φ j)) (blocks _) j
  have partition (j) := (S (φ j)).partition (rankLabels (S (φ j)) j)
  have budget (j) : (E j).rank≤R := by
    have r : (T j).carrier.rank+(E j).rank=(S (φ j)).rank := (partition j).1
    linarith only [r,bound (φ j),(T j).carrier.rank_nonneg]
  have small (j : ℕ) : (j:ℝ)*(∑ i,((E j).model.law i).real Set.univ)≤R := by
    let F := S (φ j)
    let A := univ \ rankLabels F j
    let e := (Fintype.equivFin ↥A).symm
    change (j:ℝ)*(∑ i,(F.model.law (e i).val).real Set.univ)≤R
    rw [e.sum_comp (fun a => (F.model.law a.val).real Set.univ),sum_coe_sort A (fun i => (F.model.law i).real Set.univ)]
    exact (large_multiplicity F j).trans (bound _)
  obtain ⟨A,D,ap,dp,produce⟩ := finite_openings_with_rows graphs κ kp
  have src (j : ℕ) := produce (E j) ((S (φ j)).pick_blocks (blocks _) _) (fun i => quadratic _ (((S (φ j)).label _ i).val))
  choose rk rigid rb qb make using src
  choose group opening tag using make
  have totals (j) := mul_le_mul_of_nonneg_left (budget j) dp
  obtain ⟨ψ,inc,H,witness,tight,bd,vanish⟩ := second_threshold_witness E rk rigid ap small
    (fun j => ⟨(rb j).trans (totals j),(qb j).trans (totals j)⟩) opening
  have saved : UniformRank (fun j => T (ψ j)) := fun ε ep => by
    obtain ⟨h,low⟩ := low ε ep
    exact ⟨h,fun j => low (ψ j)⟩
  refine ⟨φ ∘ ψ,mono.comp inc,fun j => (T (ψ j)).join (H j),saved.join tight,?_,?_,?_⟩
  · intro j
    obtain ⟨U,hu,eq⟩ := witness j
    exact ⟨ψ j,group (ψ j) U hu,congrArg ((T (ψ j)).join) (eq.trans (tag (ψ j) U hu))⟩
  · intro j
    obtain ⟨r,m,c,_⟩ := partition (ψ j)
    obtain ⟨r',m',c',_⟩ := Family.join_bills (T (ψ j)).carrier (H j).carrier
    obtain ⟨cc,rr,mm⟩ := bd j
    exact ⟨c'.le.trans ((add_le_add_right cc _).trans c.le),r'.le.trans ((add_le_add_right rr _).trans r.le),
      m'.le.trans ((add_le_add_right mm _).trans m.le)⟩
  · intro ε ep
    filter_upwards [vanish ε ep] with j h
    have united := (Family.join_bills (T (ψ j)).carrier (H j).carrier).1
    have r : (T (ψ j)).carrier.rank+(E (ψ j)).rank=(S (φ (ψ j))).rank := (partition (ψ j)).1
    change (S (φ (ψ j))).rank-((T (ψ j)).carrier.join (H j).carrier).rank≤ε
    rw [united]; linarith only [h,r]

end DistinctCycleLengths.Structure
