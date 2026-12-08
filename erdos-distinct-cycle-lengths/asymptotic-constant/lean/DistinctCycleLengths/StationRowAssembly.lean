module
public import DistinctCycleLengths.StationPacketLimit

/-! Finite disjoint unions of the ordinary and exceptional packet outputs
over all input rows. The laws and cycle measures are summed with their
original multiplicities. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset MeasureTheory MetricFamily Mesh Exhaustion
open scoped Classical

namespace PacketFamilies
variable {I : Type*} [Fintype I] (Y : I → Family)

def model : MetricFamily ((i : I) × Fin (Y i).size) where
  edges a := (Y a.1).model.edges a.2
  vertices a := (Y a.1).model.vertices a.2
  graph a := (Y a.1).model.graph a.2
  law a := (Y a.1).model.law a.2

def gather : Family := Family.ofFamily (model Y) (fun a => (Y a.1).adm a.2)

theorem totals : (gather Y).rank = ∑ i,(Y i).rank ∧ (gather Y).cost = ∑ i,(Y i).cost ∧
    (gather Y).cycles = ∑ i,(Y i).cycles ∧ (gather Y).profit = ∑ i,(Y i).profit := by
  have bills := Family.of_budgets (model Y) (fun a => (Y a.1).adm a.2)
  have r : (gather Y).rank = ∑ i,(Y i).rank := bills.1.trans <| Fintype.sum_sigma' (fun i j =>
    ((Y i).blockRank j:ℝ)*((Y i).model.law j).real Set.univ)
  have m : (gather Y).cost = ∑ i,(Y i).cost := bills.2.1.trans <| Fintype.sum_sigma' (fun i j =>
    ∫ x,lengthOn univ x ∂(Y i).model.law j)
  have c : (gather Y).cycles = ∑ i,(Y i).cycles := bills.2.2.trans <| Fintype.sum_sigma' (fun i j =>
    ∑ c ∈ cycles ((Y i).model.graph j), ((Y i).model.law j).map (lengthOn c))
  refine ⟨r,m,c,?_⟩
  unfold Family.profit
  rw [r,m,mul_sum,sum_sub_distrib]

theorem ready {k : ℕ} {δ c B : ℝ} (ok : ∀ i,(Y i).Ready k δ c B) : (gather Y).Ready k δ c B := by
  let e := (Fintype.equivFin ((i : I) × Fin (Y i).size)).symm
  exact ⟨fun a => (ok (e a).1).1 (e a).2,fun a => (ok (e a).1).2 (e a).2⟩

end PacketFamilies

/-- Quantities for a single source row before the finite sums are taken. -/
def RowSplitAt (d : Decorated) (V H k : ℕ) (ε δ c B : ℝ) (i : Fin d.carrier.size) : Prop :=
  let F := d.carrier
  let r := d.data.row i
  let μ := F.model.law i
  let mass := μ.real Set.univ
  ∃ O U : Family,O.Ready k δ c B ∧ O.cycles+U.cycles≤(∑ C ∈ cycles (F.model.graph i),μ.map (lengthOn C)) ∧
    2*(F.blockRank i:ℝ)*mass - (∫ x,lengthOn univ x ∂μ) -
      (6/k)*((r.atom.clipped V k:ℝ)*mass) - 2*((r.atom.high V ⌊ε*k⌋₊:ℝ)*mass) ≤ O.profit+U.profit ∧
    U.cost ≤ r.backgroundCost ⌊δ*(k:ℝ)^2⌋₊ μ +
      2*((r.atom.strip V ⌊δ*(k:ℝ)^2⌋₊:ℝ)*mass) + 4*((r.rankTail H:ℝ)*mass)

theorem split_of_rows {d : Decorated} {V H k : ℕ} {ε δ c B : ℝ}
    (rows : ∀ i,RowSplitAt d V H k ε δ c B i) : SplitAt d V H k ε δ c B := by
  choose O U ready cyc gain cost using rows
  obtain ⟨_,_,oc,op⟩ := PacketFamilies.totals O
  obtain ⟨_,um,uc,up⟩ := PacketFamilies.totals U
  refine ⟨PacketFamilies.gather O,PacketFamilies.gather U,PacketFamilies.ready _ ready,?_,?_,?_⟩
  · rw [oc,uc,← sum_add_distrib]
    exact sum_le_sum (fun i _ => cyc i)
  · rw [op,up]
    have g := sum_le_sum (s:=univ) (fun i _ => gain i)
    simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum] at g
    exact g
  · rw [um]
    have m := sum_le_sum (s:=univ) (fun i _ => cost i)
    simp only [sum_add_distrib,← mul_sum] at m
    exact m

end DistinctCycleLengths.Stations
