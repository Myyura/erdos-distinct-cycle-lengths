module
public import DistinctCycleLengths.StructureSeparators

/-! A weighted binary branch decomposition has a balanced edge cut.
At each displayed cut its graph rank loss is at most the number of
shared vertices minus one. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V]
open scoped Classical

/-- Leaves are labelled by the networks substituted for skeleton edges. -/
inductive BranchTree (A : Type*) where
  | leaf (a : A)
  | fork (l r : BranchTree A)

namespace BranchTree
variable {A : Type*} [DecidableEq A]
def labels : BranchTree A → Finset A
  | .leaf a => {a}
  | .fork l r => l.labels ∪ r.labels

def distinct : BranchTree A → Prop
  | .leaf _ => True
  | .fork l r => Disjoint l.labels r.labels ∧ l.distinct ∧ r.distinct

/-- The leaf set on one side of a tree edge (also allowing the entire tree). -/
inductive Cluster : BranchTree A → Finset A → Prop where
  | all (t) : Cluster t t.labels
  | left {l S} (r) : Cluster l S → Cluster (.fork l r) S
  | right {r S} (l) : Cluster r S → Cluster (.fork l r) S

theorem cluster_subset {t : BranchTree A} {S : Finset A} (h : Cluster t S) : S ⊆ t.labels := by
  induction h with
  | all => rfl
  | left _ _ ih => exact ih.trans subset_union_left
  | right _ _ ih => exact ih.trans subset_union_right

theorem balanced_cluster (w : A → ℕ) {t : BranchTree A} (hd : t.distinct)
    {b : ℕ} (big : b ≤ 3*∑ a ∈ t.labels,w a)
    (cap : ∀ a ∈ t.labels, 3*w a ≤ 2*b) :
    ∃ S, Cluster t S ∧ b ≤ 3*∑ a ∈ S,w a ∧ 3*∑ a ∈ S,w a ≤ 2*b := by
  induction t with
  | leaf a => exact ⟨{a},.all _,big,by simpa using cap a (by simp [labels])⟩
  | fork l r il ir =>
    by_cases stop : 3*∑ a ∈ (fork l r).labels,w a ≤ 2*b
    · exact ⟨_,.all _,big,stop⟩
    have sum : ∑ a ∈ (fork l r).labels,w a = (∑ a ∈ l.labels,w a) + ∑ a ∈ r.labels,w a :=
      sum_union hd.1
    by_cases hl : b ≤ 3*∑ a ∈ l.labels,w a
    · obtain ⟨S,h,lo,hi⟩ := il hd.2.1 hl (fun a ha => cap a (mem_union_left _ ha))
      exact ⟨S,.left r h,lo,hi⟩
    · obtain ⟨S,h,lo,hi⟩ := ir hd.2.2 (by omega) (fun a ha => cap a (mem_union_right _ ha))
      exact ⟨S,.right l h,lo,hi⟩

/-- The two sets of networks partition all the leaves and each has total
weight at most two thirds of the full weight. -/
theorem balanced_partition (w : A → ℕ) (t : BranchTree A) (hd : t.distinct) {b : ℕ}
    (total : ∑ a ∈ t.labels,w a = b) (cap : ∀ a ∈ t.labels,3*w a ≤ 2*b) :
    ∃ S, Cluster t S ∧ (3*∑ a ∈ S,w a ≤ 2*b) ∧
      (3*∑ a ∈ t.labels \ S,w a ≤ 2*b) := by
  obtain ⟨S,h,lo,hi⟩ := balanced_cluster w hd (by omega) cap
  have pair := sum_sdiff (f := w) (cluster_subset h)
  exact ⟨S,h,hi,by omega⟩
end BranchTree

/-- Graph consequence for a branch decomposition with a given boundary
width. Each cluster and its complement carry whole networks. Their
spanning-tree chord counts bound their ranks. -/
theorem balanced_rank_of_decomposition {A : Type*} [DecidableEq A] {G : E → V × V}
    (w : A → ℕ) (t : BranchTree A) (hd : t.distinct) {b k : ℕ} (P : Finset A → Part G)
    (total : ∑ a ∈ t.labels,w a = b) (cap : ∀ a ∈ t.labels,3*w a ≤ 2*b)
    (rankUpper : ∀ S ⊆ t.labels, (P S).rank ≤ (∑ a ∈ S,w a : ℕ))
    (cut : ∀ S, BranchTree.Cluster t S → let R := t.labels \ S
        Disjoint (P S).edges (P R).edges ∧
        (P S).union (P R) = P t.labels ∧ ((P S).verts ∩ (P R).verts).card ≤ k+1) :
    ∃ S, let R := t.labels \ S
      Disjoint (P S).edges (P R).edges ∧ (P S).union (P R) = P t.labels ∧
      3*(P S).rank ≤ 2*(b:ℤ) ∧ 3*(P R).rank ≤ 2*(b:ℤ) ∧
      (P t.labels).rank - k ≤ (P S).rank + (P R).rank := by
  obtain ⟨S,h,lo,hi⟩ := t.balanced_partition w hd total cap
  obtain ⟨dis,eq,bound⟩ := cut S h
  have l := rankUpper S (BranchTree.cluster_subset h)
  have r := rankUpper _ (sdiff_subset (t := S))
  have hb := partition_rank (P S) (P (t.labels \ S)) dis
  rw [eq] at hb
  exact ⟨S,dis,eq,by omega,by omega,by omega⟩

end DistinctCycleLengths.Structure
