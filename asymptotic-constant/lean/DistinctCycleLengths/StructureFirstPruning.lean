module
public import DistinctCycleLengths.StructureCentroidBudgets
public import DistinctCycleLengths.StructureTriangleBundle

/-! First graph-theoretic pruning in Lemma 4.6. Every input block yields
actual edge-disjoint surviving trees. The total rank loss is bounded by a
constant depending only on the quadratic cycle budget, the terminal-path
charge is linear in the original rank, and each station is balanced. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees RigidApex Mesh Mesh.Subdivision Stations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {m n : ℕ} {G : Edges m n}

private def PruneLight {J X : Type} (k : J→X×X) (G : Edges m n) (κ : ℝ) : Prop :=
  ∀ {B W : J→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
    (N : (i:J)→B i→External (W i)×External (W i)),EndpointIso (expand k N) G →
    (∀i,Whole (N i)) → (∀i,(k i).1≠(k i).2) → (∀i e,(N i e).1≠(N i e).2) →
    (∀i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ) →
    (∀i,2*labelledRank (N i)≤labelledRank G-1) → PrunedCenter κ G

private theorem prune_triangle (big : 3≤m+1-n) {κ : ℝ} (kp : 0≤κ)
    (quad : ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2) : PruneLight triEdge G κ := by
  intro B W _ _ N iso wn nl nn bc half
  exact bounded_pruned triEdge N iso wn nl nn bc 1 (by simp [labelledRank]) big half
    (fun a b _ => triEdge_pairs a b) kp (by unfold centerSize; omega) quad

private theorem prune_rim (H : DeletionInputs) (F : Skeleton) (v : Fin F.n)
    (max : F.graph.degree v=RigidApex.maxDegree F.graph) (big : 3≤m+1-n) {κ : ℝ} (kp : 0≤κ)
    (quad : ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2) : PruneLight (rim F v) G κ := by
  intro B W _ _ N iso wn nl nn bc half
  by_cases large : 1024*(κ+64000*κ+1) ≤ (sizeRank F.graph:ℝ)
  · exact large_pruned F v N iso H max wn nn bc big half kp quad large
  · have s : sizeRank F.graph ≤ centerSize κ := by
      have z := Nat.le_ceil (1024*(κ+64000*κ+1))
      have b : (sizeRank F.graph:ℝ)≤(⌈1024*(κ+64000*κ+1)⌉₊:ℝ) := (le_of_not_ge large).trans z
      have : sizeRank F.graph≤⌈1024*(κ+64000*κ+1)⌉₊ := by exact_mod_cast b
      unfold centerSize; omega
    have a : 1≤apexNumber F.graph := by have := (max_degree_data F.graph F.rigid).2.1; unfold apexNumber; omega
    exact bounded_pruned (rim F v) N iso wn nl nn bc _ (rim_rank F v) big half
      (fun i j ne => a.trans ((rim_counts F v H).1 i j ne)) kp s quad

private theorem pruning_grouped {J X : Type} [Fintype J] [Fintype X] (k : J→X×X)
    (C : CentroidView G) (D : Bundling C.graph k) (three : 3≤Fintype.card C.verts)
    (big : 3≤m+1-n) (h : Whole G) {κ : ℝ} (kp : 0≤κ) (quad : ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2)
    (light : PruneLight k G κ) :
    PrunedCenter κ G := by
  classical
  have nl (i) : (k i).1≠(k i).2 := by
    obtain ⟨e,rfl⟩ := D.onto i
    intro hh
    have equal : (onEnds D.vert (k (D.tag e))).1=(onEnds D.vert (k (D.tag e))).2 := congrArg D.vert hh
    rcases D.ends e with he|he
    · exact C.noloop e (he ▸ equal)
    · exact C.noloop e ((he ▸ equal).symm)
  by_cases half : ∀i,2*labelledRank (D.grouped C.net i)≤labelledRank G-1
  · exact light (D.grouped C.net) ((D.groupedIso C.net).trans C.output) (D.grouped_whole C.net C.netWhole) nl
      (D.grouped_noloop C.net C.netNonloop) (D.grouped_closed C.net C.netWhole C.netBico) half
  · push Not at half
    obtain ⟨j,heavy⟩ := half
    exact parallel_pruned (heavy_presentation C D three j (nl j) heavy.le) h big kp quad

theorem first_centroid_pruning (H : DeletionInputs) (G : Edges m n) (cyclic : isCyclicBlock G=true)
    {κ : ℝ} (kp : 0≤κ) (quad : ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2) : PrunedCenter κ G := by
  classical
  by_cases big : 3≤m+1-n
  · have full : Whole G := Mesh.EarCount.block_connected cyclic
    obtain ⟨C,small|rigid⟩ := block_centroid G cyclic big
    · have hm : 0<m := by omega
      obtain ⟨⟨i,e⟩,_⟩ := C.output.edge.surjective ⟨0,hm⟩
      have two : 2≤Fintype.card C.verts := Fintype.one_lt_card_iff.mpr ⟨_,_,C.noloop i⟩
      by_cases exactly : Fintype.card C.verts=2
      · exact parallel_pruned (two_vertex_presentation C exactly) full big kp quad
      · have order : Fintype.card C.verts=3 := by omega
        let D := triangleBundle C order
        exact pruning_grouped triEdge C D order.ge big full kp quad (prune_triangle big kp quad)
    · let F := simpleCenter C rigid
      obtain ⟨_,maxRank,v,max⟩ := max_degree_data F.graph F.rigid
      let D := rimBundle C v
      have three : 3≤Fintype.card C.verts := rigid.1.le
      exact pruning_grouped (rim F v) C D three big full kp quad (prune_rim H F v max big kp quad)
  · let T : CentroidTrees G := ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩
    have rank : T.rank=0 := by simp [T,CentroidTrees.rank]
    have paths : T.paths=0 := by simp [T,CentroidTrees.paths]
    refine ⟨T,rank ▸ Nat.zero_le _,?_,?_,fun i => Fin.elim0 i⟩
    · rw [rank,Nat.cast_zero,sub_zero]
      have low : m+1-n≤centerSize κ := by unfold centerSize; omega
      exact (show ((m+1-n:ℕ):ℝ)≤centerSize κ by exact_mod_cast low).trans (le_add_of_nonneg_right (by positivity))
    · rw [paths,Nat.cast_zero]
      exact mul_nonneg (centerPaths_nonneg kp) (Nat.cast_nonneg _)

end DistinctCycleLengths.Structure
