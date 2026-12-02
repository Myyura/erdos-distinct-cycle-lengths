module
public import DistinctCycleLengths.OpeningTreePieces

/-! The constant cost of opening a detached station is paid only when
that station exceeds the first threshold. Summing over trees therefore
introduces no error proportional to the number of trees. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.TreePieces
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees NetworkBudget
open scoped Classical
variable {m n K U : ℕ} {G : Edges m n} (t : EmbeddedTree G)
variable {r q : Fin t.row.stationCount→RankList} {A : ℝ}
variable (O : ∀i,GraphOpening (networkGraph (t.net i)) (r i) (q i) K U A)

theorem network_order (N : Network) : N.edgeCount+1-Fintype.card (External (Fin N.insideCount))=N.rank := by
  simp [Network.rank,External,add_comm]

theorem upper : (packet t O).output.rowRank ≤ t.m+1-t.n := by
  rw [total_rank]
  apply le_trans _ (t.lightPacket K).upper
  apply Nat.add_le_add_left
  apply sum_le_sum; intro i _
  exact (O i).upper.trans_eq (network_order _)

def allRanks (r : Fin t.row.stationCount→RankList) := RankList.join (roster t r)
theorem rank_select (p : ℕ→Prop) : (allRanks t r).select p=t.stations.select p+∑ i,(r i).select p := by
  rw [allRanks,RankList.select_join,Fintype.sum_option]
  rfl

theorem rank_total : (allRanks t r).total=t.stations.total+∑ i,(r i).total := by
  rw [allRanks,RankList.total_join,Fintype.sum_option]
  rfl

theorem deficit (Ap : 0≤A) :
    ((t.m+1-t.n:ℕ):ℝ)-((packet t O).output.rowRank:ℝ) ≤
    (A+1)*(((U:ℝ)+1)*((allRanks t r).select (K<·):ℝ)+((RankList.join q).select (fun s => U≤2*s):ℝ)) := by
  let H := univ\t.light K
  let a (i) := (r i).select (K<·)
  let b (i) := (q i).select (fun s => U≤2*s)
  let light := (t.lightPacket K).packet.output.rowRank
  have low := (t.lightPacket K).lower
  rw [←t.heavy_count] at low
  have low' : ((t.m+1-t.n:ℕ):ℝ) ≤ light+(∑i∈H,((t.net i).rank:ℝ))+(H.card:ℝ) := by exact_mod_cast low
  have h (i) : ((t.net i).rank:ℝ)-((O i).output.rowRank:ℝ) ≤ A*(1+((U:ℝ)+1)*(a i:ℝ)+(b i:ℝ)) := by
    have p := (O i).deficit
    rw [network_order] at p
    exact p
  have sa : (∑i∈H,(a i:ℝ)) ≤ ∑i : Fin t.row.stationCount,(a i:ℝ) :=
    sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have sb : (∑i∈H,(b i:ℝ)) ≤ ∑i : Fin t.row.stationCount,(b i:ℝ) :=
    sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have sum := sum_le_sum (s:=H) (fun i _ => h i)
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum] at sum
  simp only [sum_const,nsmul_eq_mul,mul_one] at sum
  have net : (∑i∈H,((t.net i).rank:ℝ))-(∑i∈H,((O i).output.rowRank:ℝ)) ≤
      A*((H.card:ℝ)+((U:ℝ)+1)*(∑i,(a i:ℝ))+(∑i,(b i:ℝ))) := sum.trans
    (mul_le_mul_of_nonneg_left (by
      have m := mul_le_mul_of_nonneg_left sa (show (0:ℝ)≤(U:ℝ)+1 by positivity)
      linarith only [m,sb]) Ap)
  rw [total_rank,rank_select,RankList.select_join,←t.heavy_count]
  push_cast
  change ((t.m+1-t.n:ℕ):ℝ)-((light:ℝ)+∑i∈H,((O i).output.rowRank:ℝ)) ≤
    (A+1)*(((U:ℝ)+1)*((H.card:ℝ)+∑i,(a i:ℝ))+(∑i,(b i:ℝ)))
  have hc : (H.card:ℝ)≤((U:ℝ)+1)*H.card := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) U) (Nat.cast_nonneg (α:=ℝ) H.card)]
  have lift := mul_le_mul_of_nonneg_left hc Ap
  have pos : 0≤((U:ℝ)+1)*(∑i,(a i:ℝ))+(∑i,(b i:ℝ)) := by positivity
  linarith only [low',net,hc,lift,pos]

end DistinctCycleLengths.Structure.TreePieces
end
