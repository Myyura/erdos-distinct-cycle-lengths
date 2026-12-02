module
public import DistinctCycleLengths.StructureFirstThreshold

/-! It suffices to open blocks whose ranks escape to infinity. The
small part of every original source is returned unchanged and its
cycle, rank and length budgets are added back exactly. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Poisson Exhaustion Stations
open scoped Classical Topology
noncomputable section

def EscapingStructure : Prop := ∀ (κ R M : ℝ),0<κ → ∀ S : ℕ→Family,
  (∀ j,(S j).Blocks ∧ (S j).cycles≤volume ∧ (S j).rank≤R ∧ (S j).cost≤M ∧
    (∀ i, ((S j).count i:ℝ) ≤ κ*((S j).blockRank i:ℝ)^2) ∧ (∀ i,j≤(S j).blockRank i) ∧
    (j:ℝ)*(∑ i,((S j).model.law i).real Set.univ) ≤ R) →
  ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∃ H : ℕ→Decorated,Tight H ∧
    (∀ j,(H j).carrier.cycles≤(S (φ j)).cycles ∧ (H j).carrier.rank≤(S (φ j)).rank ∧ (H j).carrier.cost≤(S (φ j)).cost) ∧
    ∀ ε : ℝ,0<ε → ∀ᶠ j : ℕ in atTop,(S (φ j)).rank-(H j).carrier.rank≤ε

theorem structure_of_escaping (openBlocks : EscapingStructure) : Structure46 := by
  intro κ R M kp S source
  let blocks (j) := (source j).1
  obtain ⟨φ,mono,tight,split⟩ := first_threshold S blocks (fun j => (source j).2.2.1)
  let E j := escapingBlocks (S (φ j)) j
  let T j := savedBlocks (S (φ j)) (blocks (φ j)) j
  have totals j := split j
  have bounds j : (E j).Blocks ∧ (E j).cycles≤volume ∧ (E j).rank≤R ∧ (E j).cost≤M ∧
      (∀ i, ((E j).count i:ℝ) ≤ κ*((E j).blockRank i:ℝ)^2) ∧ (∀ i,j≤(E j).blockRank i) ∧
      (j:ℝ)*(∑ i,((E j).model.law i).real Set.univ)≤R := by
    obtain ⟨r,m,c,b,high,mass⟩ := totals j
    refine ⟨b,?_,?_,?_,?_,high,mass⟩
    · exact (Measure.le_add_left le_rfl).trans (c.le.trans (source _).2.1)
    · exact (le_add_of_nonneg_left (T j).carrier.rank_nonneg).trans (r.le.trans (source _).2.2.1)
    · exact (le_add_of_nonneg_left (T j).carrier.cost_nonneg).trans (m.le.trans (source _).2.2.2.1)
    · intro i; exact (source _).2.2.2.2 ((S (φ j)).label _ i).val
  obtain ⟨ψ,inc,H,ht,bd,vanish⟩ := openBlocks κ R M kp E bounds
  refine ⟨φ ∘ ψ,mono.comp inc,fun j => (T (ψ j)).join (H j),(tight.comp inc.tendsto_atTop).join ht,?_,?_⟩
  · intro j
    obtain ⟨r,m,c,_⟩ := totals (ψ j)
    obtain ⟨r',m',c',_⟩ := Family.join_bills (T (ψ j)).carrier (H j).carrier
    obtain ⟨cc,rr,mm⟩ := bd j
    exact ⟨c'.le.trans ((add_le_add_right cc _).trans c.le),r'.le.trans ((add_le_add_right rr _).trans r.le),
      m'.le.trans ((add_le_add_right mm _).trans m.le)⟩
  · intro ε ep
    filter_upwards [vanish ε ep] with j lost
    have united := (Family.join_bills (T (ψ j)).carrier (H j).carrier).1
    have r := (totals (ψ j)).1
    change (T (ψ j)).carrier.rank+(E (ψ j)).rank=(S (φ (ψ j))).rank at r
    change (S (φ (ψ j))).rank-((T (ψ j)).carrier.join (H j).carrier).rank≤ε
    rw [united]
    linarith only [r,lost]

end
end DistinctCycleLengths.Structure
