module
public import DistinctCycleLengths.StructureHeavyBundle
public import DistinctCycleLengths.StructureBlockCenter

/-! A heavy parallel group in a centroid view already provides a balanced
cut at a cost of at most two units of rank. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.EarCount MetricTrees
open scoped Classical
variable {m n : ℕ} {G : Edges m n} (C : CentroidView G)

theorem labelled_source_rank (big : 3≤m+1-n) : labelledRank G = (m+1-n : ℕ) := by
  simp [labelledRank]; omega

theorem netrank_nonnegative {A X : Type*} [Fintype A] [Fintype X] (g : A → X × X) (h : Whole g) :
    0 ≤ labelledRank g := by
  have e := whole_edge_budget g h
  unfold labelledRank; omega

theorem netrank_nat {A X : Type*} [Fintype A] [Fintype X] (g : A → X × X) (h : Whole g) :
    (Fintype.card A+1-Fintype.card X : ℕ) = labelledRank g := by
  have e := whole_edge_budget g h
  unfold labelledRank; omega

variable {J X : Type*} [DecidableEq J] {k : J → X × X} (D : Bundling C.graph k)

theorem heavy_parallel_cut (big : 3≤m+1-n) (conn : spans G univ) (j : J)
    (heavy : labelledRank G-1 < 2*labelledRank (D.grouped C.net j)) :
    ∃ P R : Part G, Disjoint P.edges R.edges ∧ P.edges ∪ R.edges=univ ∧
      3*P.rank ≤ 2*(m+1-n : ℕ) ∧ 3*R.rank ≤ 2*(m+1-n : ℕ) ∧
      (m+1-n : ℕ)-(2:ℤ) ≤ P.rank+R.rank := by
  classical
  let own := edgeOwner C.output.edge
  obtain ⟨T,hT,sub⟩ := exists_tree_subset G conn
  let w := networkWeight own T
  let b := m+1-n
  have sum : ∑ i,w i=b := by
    have both := chord_weight G own T univ
    have full : (networkPart G own univ).edges=univ := by ext; simp [networkPart]
    rw [full,card_sdiff_of_subset sub,card_univ,Fintype.card_fin] at both
    have size := ((mem_trees G).mp hT).2
    change ∑ i,networkWeight own T i = m+1-n
    rw [←both];omega
  have global : spans (labelled C.output.edge C.output.vertex (expand C.graph C.net)) T := by
    rw [C.output.labelled_eq]; exact ((mem_trees G).mp hT).1
  have cap (i : C.edges) : 3*w i≤2*b := by
    have hi := C.balanced i
    have h := expanded_weight_cap C.graph C.net _ _ T global i
    have eq := netrank_nat (C.net i) (C.netWhole i)
    rw [labelled_source_rank big] at hi
    change w i ≤ _ at h
    dsimp [b]; omega
  let iso := (D.groupedIso C.net).trans C.output
  have lower := network_weight_floor k (D.grouped C.net) iso T (tree_independent G hT) j
  have mass := bundle_weight_sum D C.net C.output T j
  change (∑ i ∈ univ.filter (fun i => D.tag i=j),w i) = networkWeight (edgeOwner iso.edge) T j at mass
  have third : b ≤ 3*∑ i ∈ univ.filter (fun i => D.tag i=j),w i := by
    rw [mass];rw [labelled_source_rank big] at heavy
    dsimp [b];omega
  obtain ⟨S,l,r,width⟩ := balanced_heavy_bundle D j w b sum cap third
  exact realize_cut C.graph C.net C.output T (tree_independent G hT) S 2 big l r (by exact_mod_cast width)

end DistinctCycleLengths.Structure
