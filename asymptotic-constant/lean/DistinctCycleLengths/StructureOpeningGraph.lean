module
public import DistinctCycleLengths.StructureOpeningRosters
public import DistinctCycleLengths.StructureFiniteOpenings

/-! A graph-theoretic conversion with finite labels suffices. The input
has no metric laws, limits or measurable kernels: new lengths and the
measures of the output rows are constructed by projection and addition. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Exhaustion Stations
open scoped Classical Topology
noncomputable section

structure GraphOpening {m n : ℕ} (G : Edges m n) (r q : RankList) (K U : ℕ) (A : ℝ) where
  output : RowOpening G
  owner : output.Entry → Fin r.count
  below : ∀ t,output.entryValue t ≤ r.size (owner t)
  retained : ∀ t,r.size (owner t) ≤ K
  charge : ∀ b,(∑ t∈univ.filter (fun t => owner t=b),output.entryValue t) ≤ r.size b
  upper : output.rowRank ≤ m+1-n
  deficit : ((m+1-n:ℕ):ℝ)-(output.rowRank:ℝ) ≤ A*(1+((U:ℝ)+1)*(r.select (K < ·):ℝ)+(q.select (fun t => U≤2*t):ℝ))

def GraphOpenings : Prop := ∀ κ : ℝ,0<κ → ∃ A D : ℝ,0≤A ∧ 0≤D ∧
  ∀ {m n : ℕ} (G : Edges m n),isCyclicBlock G=true → ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2 →
    ∃ r q : RankList,(r.total:ℝ)≤D*((m+1-n:ℕ):ℝ) ∧ (q.total:ℝ)≤D*((m+1-n:ℕ):ℝ) ∧
      ∀ U : ℕ,4≤U → Nonempty (GraphOpening G r q (U^2) U A)

theorem assemble_opening_witness (F : Family) (r q : Fin F.size→RankList) {K U : ℕ} {A : ℝ}
    (p : ∀ i,GraphOpening (F.model.graph i) (r i) (q i) K U A) :
    ∃ o : Opening (wholeInventory F r) (wholeInventory F q) K U A,o.result=OpenAssembly.assembled F (fun i => (p i).output) := by
  let s i := (p i).output
  let d := OpenAssembly.assembled F s
  let own i := (p i).owner
  let e := OpenAssembly.entryEquiv F s
  obtain ⟨rank,cost,cycles⟩ := OpenAssembly.bills F s
  refine ⟨⟨d,OpenAssembly.originalOwner F r s own,?_,?_,?_,cycles,?_,cost,?_⟩,rfl⟩
  · intro a; exact (p (e a).1).below (e a).2
  · intro a; exact (p (e a).1).retained (e a).2
  · rintro ⟨i,b⟩
    rw [OpenAssembly.owner_bill F r s own i b]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((p i).charge b)) measureReal_nonneg
  · change (OpenAssembly.assembled F s).carrier.rank≤F.rank
    rw [rank]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((p i).upper)) measureReal_nonneg)
  · change F.rank-(OpenAssembly.assembled F s).carrier.rank ≤ _
    rw [rank,occurrence_sum,occurrence_sum]
    have per (i) := mul_le_mul_of_nonneg_right (p i).deficit
      (measureReal_nonneg (μ:=F.model.law i) (s:=Set.univ))
    have all := sum_le_sum (s:=univ) (fun i _ => per i)
    simp only [sub_mul,add_mul,mul_assoc,one_mul,sum_sub_distrib,sum_add_distrib,← mul_sum] at all
    unfold Family.rank MetricFamily.integratedRank
    rw [add_mul,one_mul]; exact all

theorem assemble_opening (F : Family) (r q : Fin F.size→RankList) {K U : ℕ} {A : ℝ}
    (p : ∀ i,GraphOpening (F.model.graph i) (r i) (q i) K U A) :
    Nonempty (Opening (wholeInventory F r) (wholeInventory F q) K U A) := by
  obtain ⟨o,_⟩ := assemble_opening_witness F r q p
  exact ⟨o⟩

theorem finite_openings_with_rows (graph : GraphOpenings) : ∀ κ : ℝ,0<κ → ∃ A D : ℝ,0≤A ∧ 0≤D ∧ ∀ F : Family,
  F.Blocks → (∀ i,(F.count i:ℝ)≤κ*(F.blockRank i:ℝ)^2) →
    ∃ rk rigid : RankInventory F,(∑ a,rk.mass a)≤D*F.rank ∧ (∑ a,rigid.mass a)≤D*F.rank ∧
      ∀ U : ℕ,4≤U → ∃ (g : ∀i,RowOpening (F.model.graph i)) (o : Opening rk rigid (U^2) U A),
        o.result=OpenAssembly.assembled F g := by
  intro κ kp
  obtain ⟨A,D,ap,dp,graphs⟩ := graph κ kp
  refine ⟨A,D,ap,dp,?_⟩
  intro F blocks quadratic
  choose r q rb qb openAt using fun i => graphs (F.model.graph i) (blocks i) (quadratic i)
  have resource (t : Fin F.size→RankList) (le : ∀i,((t i).total:ℝ)≤D*(F.blockRank i:ℝ)) :
      (∑ a,(wholeInventory F t).mass a) ≤ D*F.rank := by
    rw [inventory_sum]
    change _ ≤ D*∑ i,_
    rw [mul_sum]; apply sum_le_sum; intro i _
    exact (mul_le_mul_of_nonneg_right (le i) measureReal_nonneg).trans_eq (mul_assoc ..)
  refine ⟨wholeInventory F r,wholeInventory F q,resource r rb,resource q qb,?_⟩
  intro U u4
  let p i := (openAt i U u4).some
  exact ⟨fun i => (p i).output,assemble_opening_witness F r q p⟩

theorem finite_openings_of_graph (graph : GraphOpenings) : FiniteOpenings := by
  intro κ kp
  obtain ⟨A,D,ap,dp,all⟩ := finite_openings_with_rows graph κ kp
  refine ⟨A,D,ap,dp,?_⟩
  intro F blocks counts
  obtain ⟨r,q,rb,qb,openAt⟩ := all F blocks counts
  refine ⟨r,q,rb,qb,?_⟩
  intro U u4
  obtain ⟨_,o,_⟩ := openAt U u4
  exact ⟨o⟩

theorem structure_of_graph_openings (h : GraphOpenings) : Structure46 :=
  structure_of_finite_openings (finite_openings_of_graph h)

end
end DistinctCycleLengths.Structure
