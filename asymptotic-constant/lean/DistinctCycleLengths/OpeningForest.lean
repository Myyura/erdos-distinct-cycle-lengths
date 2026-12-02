module
public import DistinctCycleLengths.OpeningTreeBills
public import DistinctCycleLengths.StructureFirstPruning

/-! Combining the openings from all trees pruned out of one graph. Rank
owners are taken from the original forest before choosing a threshold. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.Forest
open Finset Mesh Mesh.Subdivision NetworkBudget
open scoped Classical
variable {m n K U : ℕ} {G : Edges m n} (T : CentroidTrees G)
abbrev ListFamily := (i : Fin T.size)→Fin (T.tree i).row.stationCount→RankList
variable (r q : ListFamily T) {A : ℝ}
def ranks := RankList.join (fun i => TreePieces.allRanks (T.tree i).self (r i))
def branches := RankList.join (fun i => RankList.join (q i))
variable (O : ∀i j,GraphOpening (networkGraph ((T.tree i).net j)) (r i j) (q i j) K U A)
def part (i : Fin T.size) :=
  (TreePieces.packet (T.tree i).self (O i)).push (T.tree i).into

theorem apart : PacketUnion.Apart (part T r q O) := by
  intro i j ne
  exact pushed_apart (T.tree i).into (T.tree j).into (T.separate i j ne) _ _

def packet : RowPacket G (ranks T r) K := PacketUnion.packet (part T r q O) (apart T r q O)

theorem rank : (packet T r q O).output.rowRank =
    ∑ i,(TreePieces.packet (T.tree i).self (O i)).output.rowRank :=
  PacketUnion.complete_rank (part T r q O) (apart T r q O)

theorem upper : (packet T r q O).output.rowRank ≤ T.rank := by
  rw [rank]
  exact sum_le_sum (fun i _ => TreePieces.upper (T.tree i).self (O i))

theorem deficit (Ap : 0≤A) :
    (T.rank:ℝ)-((packet T r q O).output.rowRank:ℝ) ≤
     (A+1)*(((U:ℝ)+1)*((ranks T r).select (K<·):ℝ)+((branches T q).select (fun s => U≤2*s):ℝ)) := by
  rw [rank,ranks,branches,RankList.select_join,RankList.select_join]
  have h := sum_le_sum (s:=univ) (fun i _ => TreePieces.deficit (T.tree i).self (O i) Ap)
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib,←mul_sum] at h
  simp only [CentroidTrees.rank,Nat.cast_sum]
  convert h using 1
  · congr 1

theorem resource (D : ℝ) (bill : ∀ i j,((r i j).total:ℝ)+((q i j).total:ℝ) ≤ D*((T.tree i).net j).paths) :
    ((ranks T r).total:ℝ)+((branches T q).total:ℝ) ≤ (D+1)*T.paths := by
  have localBill (i : Fin T.size) :
      ((TreePieces.allRanks (T.tree i).self (r i)).total:ℝ)+((RankList.join (q i)).total:ℝ) ≤
      (D+1)*∑ j,(((T.tree i).net j).paths:ℝ) := by
    let t := T.tree i
    have paths (j) : ((t.net j).rank:ℝ) ≤ (t.net j).paths := by
      exact_mod_cast (Nat.le_add_right (t.net j).rank 1).trans (t.net j).rank_lt_paths
    have base : (t.self.stations.total:ℝ) ≤ ∑ j,((t.net j).paths:ℝ) := by
      change ((∑ j,(t.net j).rank : ℕ):ℝ) ≤ _
      rw [Nat.cast_sum]
      exact sum_le_sum (fun j _ => paths j)
    have caps := sum_le_sum (s:=univ) (fun j _ => bill i j)
    rw [sum_add_distrib,←mul_sum] at caps
    rw [TreePieces.rank_total,RankList.total_join]
    push_cast
    dsimp only [t] at base
    rw [add_assoc,add_mul,one_mul,add_comm (D*_)]
    exact add_le_add base caps
  have all := sum_le_sum (s:=univ) (fun i _ => localBill i)
  rw [sum_add_distrib,←mul_sum] at all
  rw [ranks,branches,RankList.total_join,RankList.total_join]
  push_cast
  unfold CentroidTrees.paths
  push_cast
  exact all

end DistinctCycleLengths.Structure.Forest
end
