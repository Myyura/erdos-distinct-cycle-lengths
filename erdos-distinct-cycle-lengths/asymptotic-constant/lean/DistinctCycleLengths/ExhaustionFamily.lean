module

public import DistinctCycleLengths.StationFamilies
public import DistinctCycleLengths.CutoffConsequences
public import DistinctCycleLengths.PrescribedMesh

/-! Finite metric families with a fixed external type for the exhaustion
sequence. Reindexing, disjoint union, and restriction to selected graph
types preserve their actual weighted measurements. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Finset MeasureTheory MetricFamily Mesh Mesh.Poisson
open scoped Classical BigOperators ENNReal
noncomputable section

structure Family where
  size : ℕ
  model : MetricFamily (Fin size)
  adm : model.Admissible
namespace Family
abbrev rank (F : Family) := F.model.integratedRank
abbrev cost (F : Family) := F.model.integratedCost
abbrev cycles (F : Family) := F.model.cycleMeasure
def profit (F : Family) := 2*F.rank-F.cost
def blockRank (F : Family) (i : Fin F.size) := F.model.edges i+1-F.model.vertices i
def count (F : Family) (i : Fin F.size) := (Mesh.cycles (F.model.graph i)).card
def Blocks (F : Family) := ∀ i,isCyclicBlock (F.model.graph i)=true
def Affordable (F : Family) := ∀ i, ∀ᵐ w ∂F.model.law i, lengthOn univ w ≤ 2*(F.blockRank i:ℝ)
def Ready (F : Family) (k : ℕ) (δ c B : ℝ) := (∀ i,F.count i≤k^2) ∧
  ∀ i,RateTest (F.model.graph i) (δ*(k:ℝ)^2) (c*(k:ℝ)^2) (B*Real.log k)

theorem rank_nonneg (F : Family) : 0≤F.rank := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
theorem cost_nonneg (F : Family) : 0≤F.cost := sum_nonneg fun i _ => integral_nonneg_of_ae
  ((F.adm i).2.2.1.mono fun _ hw => sum_nonneg (fun e _ => (hw e).le))

def ofFamily {I : Type*} [Fintype I] (F : MetricFamily I) (adm : F.Admissible) : Family :=
  ⟨Fintype.card I,F.reindex (Fintype.equivFin I).symm,fun _ => adm _⟩
theorem of_budgets {I : Type*} [Fintype I] (F : MetricFamily I) (adm : F.Admissible) :
    (ofFamily F adm).rank=F.integratedRank ∧ (ofFamily F adm).cost=F.integratedCost ∧
    (ofFamily F adm).cycles=F.cycleMeasure := ⟨reindex_rank ..,reindex_cost ..,reindex_cycles ..⟩

def join (F H : Family) : Family :=
  ofFamily (F.model.join H.model) (fun i => by cases i with | inl i => exact F.adm i | inr i => exact H.adm i)

theorem join_bills (F H : Family) :
    (join F H).rank=F.rank+H.rank ∧ (join F H).cost=F.cost+H.cost ∧
    (join F H).cycles=F.cycles+H.cycles ∧ (join F H).profit=F.profit+H.profit := by
  obtain ⟨r,m,c⟩ := of_budgets (F.model.join H.model) _
  obtain ⟨r',m',c'⟩ := join_budgets F.model H.model
  have rank : (join F H).rank=F.rank+H.rank := r.trans r'
  have cost : (join F H).cost=F.cost+H.cost := m.trans m'
  exact ⟨rank,cost,c.trans c',by unfold profit; rw [rank,cost]; ring⟩

theorem join_ready (F H : Family) {k : ℕ} {δ c B : ℝ} (l : F.Ready k δ c B) (r : H.Ready k δ c B) :
    (join F H).Ready k δ c B := by
  let e := (Fintype.equivFin (Fin F.size ⊕ Fin H.size)).symm
  constructor
  · intro i; change (Mesh.cycles ((F.model.join H.model).graph (e i))).card ≤ _
    cases e i with | inl j => exact l.1 j | inr j => exact r.1 j
  · intro i; change RateTest ((F.model.join H.model).graph (e i)) _ _ _
    cases e i with | inl j => exact l.2 j | inr j => exact r.2 j

def pick (F : Family) (s : Finset (Fin F.size)) := ofFamily (finitePart F.model s) (fun i => F.adm i.val)
def label (F : Family) (s : Finset (Fin F.size)) (j : Fin (F.pick s).size) : ↥s := (Fintype.equivFin ↥s).symm j

theorem pick_bills (F : Family) (s : Finset (Fin F.size)) :
    (F.pick s).rank=∑ i ∈ s,typeRank F.model i ∧ (F.pick s).cost=∑ i ∈ s,typeCost F.model i ∧
    (F.pick s).cycles=∑ i ∈ s,typeCycles F.model i := by
  obtain ⟨r,c,q⟩ := of_budgets (finitePart F.model s) _
  exact ⟨r.trans (sum_coe_sort s (typeRank F.model)),c.trans (sum_coe_sort s (typeCost F.model)),q.trans (sum_coe_sort s (typeCycles F.model))⟩

theorem partition (F : Family) (s : Finset (Fin F.size)) :
    (F.pick s).rank+(F.pick (univ \ s)).rank=F.rank ∧
    (F.pick s).cost+(F.pick (univ \ s)).cost=F.cost ∧
    (F.pick s).cycles+(F.pick (univ \ s)).cycles=F.cycles ∧
    (F.pick s).profit+(F.pick (univ \ s)).profit=F.profit := by
  obtain ⟨r,m,c⟩ := pick_bills F s
  obtain ⟨r',m',c'⟩ := pick_bills F (univ \ s)
  have rank := sum_add_sum_compl s (typeRank F.model)
  have cost := sum_add_sum_compl s (typeCost F.model)
  have cycles := sum_add_sum_compl s (typeCycles F.model)
  change _ + (∑ i ∈ univ \ s,_) = _ at rank cost cycles
  have rr : (F.pick s).rank+(F.pick (univ \ s)).rank=F.rank := by rw [r,r']; exact rank
  have mm : (F.pick s).cost+(F.pick (univ \ s)).cost=F.cost := by rw [m,m']; exact cost
  exact ⟨rr,mm,by rw [c,c']; exact cycles,by unfold profit; rw [← rr,← mm]; ring⟩

theorem pick_blocks (F : Family) (b : F.Blocks) (s : Finset (Fin F.size)) : (F.pick s).Blocks :=
  fun i => b (F.label s i).val

theorem pick_affordable (F : Family) (a : F.Affordable) (s : Finset (Fin F.size)) : (F.pick s).Affordable :=
  fun i => a (F.label s i).val

theorem affordable_cost (F : Family) (h : F.Affordable) : F.cost ≤ 2*F.rank := by
  change (∑ i,∫ w,lengthOn univ w ∂F.model.law i) ≤ 2*∑ i,_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let := (F.adm i).1
  have le := integral_mono_ae (F.adm i).2.2.2 (integrable_const _) (h i)
  rw [integral_const,smul_eq_mul] at le
  change _ ≤ 2*((F.blockRank i:ℝ)*_)
  exact le.trans_eq (by ring)

theorem realize (F : Family) {k : ℕ} {δ c B A : ℝ} (kp : 0<k) (cap : F.cycles≤volume)
    (test : F.Ready k δ c B) (net : sharpCoefficient^2-A/k ≤ F.profit-2/k) : RateMesh k A δ c B := by
  obtain ⟨y,hy,support,low⟩ := rounding_rateTest F.model kp F.adm cap test.1 test.2
  exact ⟨y,hy,net.trans low,fun b hb => ⟨(support b hb).2,(support b hb).1⟩⟩

end Family
end
end DistinctCycleLengths.Exhaustion
