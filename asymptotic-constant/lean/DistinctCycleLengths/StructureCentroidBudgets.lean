module
public import DistinctCycleLengths.StructureCentroidTrees
public import DistinctCycleLengths.CentroidTreeReduction

/-! Uniform constants for the pruning carried out at the first centroid.
These bounds apply to the true station networks and the surviving labelled
subgraphs before the second truncation. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
noncomputable section
open Finset TwoTrees RigidApex Mesh Mesh.Subdivision Stations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} {G : Edges m n}

def centerSize (κ : ℝ) : ℕ := ⌈1024*(κ+64000*κ+1)⌉₊+2
def centerLoss (κ : ℝ) : ℝ := centerSize κ + 64016*κ
def centerPaths (κ : ℝ) : ℝ := 12*κ+(2^(6*centerSize κ):ℕ)
def PrunedCenter (κ : ℝ) (G : Edges m n) : Prop :=
  ∃ T : CentroidTrees G,T.rank≤m+1-n ∧ ((m+1-n:ℕ):ℝ)-T.rank ≤ centerLoss κ ∧
    (T.paths:ℝ)≤centerPaths κ*((m+1-n:ℕ):ℝ) ∧ T.Balanced (m+1-n)

theorem centerLoss_nonneg {κ : ℝ} (kp : 0≤κ) : 0≤centerLoss κ := by unfold centerLoss; positivity
theorem centerPaths_nonneg {κ : ℝ} (kp : 0≤κ) : 0≤centerPaths κ := by unfold centerPaths; positivity

theorem parallel_pruned (p : ParallelPresentation G) (h : Whole G) (big : 3≤m+1-n) {κ : ℝ} (kp : 0≤κ)
    (quad : ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2) : PrunedCenter κ G := by
  obtain ⟨hm,hn,c,b⟩ := p.output_bounds big h quad
  let t := p.embedded h
  refine ⟨.single t,?_,?_,?_,fun _ i => b i⟩
  · simp [t,hm,hn]
  · simpa [t,hm,hn] using centerLoss_nonneg kp
  · rw [CentroidTrees.single_paths]
    refine c.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    unfold centerPaths
    linarith [Nat.cast_nonneg (α:=ℝ) (2^(6*centerSize κ))]

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
variable {B W : I→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
variable (g : I→X×X) (N : (i:I)→B i→External (W i)×External (W i))
variable (iso : EndpointIso (expand g N) G) (wn : ∀i,Whole (N i))
    (nl : ∀i,(g i).1≠(g i).2) (nn : ∀i e,(N i e).1≠(N i e).2)
    (bc : ∀i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
include iso wn nl nn bc in
theorem bounded_pruned (s : ℕ) (rs : labelledRank g=(s:ℤ))
    (big : 3≤m+1-n) (half : ∀i,2*labelledRank (N i)≤labelledRank G-1)
    (pair : ∀i j,i≠j → 1≤(cyclePairs g i j).card) {κ : ℝ} (kp : 0≤κ) (sb : s≤centerSize κ)
    (quad : ((cycles G).card:ℝ) ≤ κ*((m+1-n:ℕ):ℝ)^2) : PrunedCenter κ G := by
  obtain ⟨T,rank,paths,bal⟩ := independent_centroid_trees g N iso wn nl nn bc s _ rs big half pair kp sb quad
  refine ⟨T,by omega,?_,paths,bal⟩
  have hs : (s:ℝ)≤centerSize κ := by exact_mod_cast sb
  have ht : (T.rank:ℝ)+s=(m+1-n:ℕ) := by exact_mod_cast rank
  unfold centerLoss
  linarith

theorem large_pruned (F : Skeleton) (v : Fin F.n) {B W : ApexLabels F.graph v → Type}
    [∀i,Fintype (B i)] [∀i,Fintype (W i)]
    (N : (i : ApexLabels F.graph v) → B i → External (W i)×External (W i))
    (iso : EndpointIso (expand (rim F v) N) G)
    (H : DeletionInputs) (max : F.graph.degree v=RigidApex.maxDegree F.graph)
    (wn : ∀i,Whole (N i)) (nn : ∀i e,(N i e).1≠(N i e).2)
    (bc : ∀i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
    (big : 3≤m+1-n) (half : ∀i,2*labelledRank (N i)≤labelledRank G-1)
    {κ : ℝ} (kp : 0≤κ) (quad : ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2)
    (large : 1024*(κ+64000*κ+1) ≤ (sizeRank F.graph:ℝ)) : PrunedCenter κ G := by
  obtain ⟨t,h,u,paths,bal⟩ := large_centroid_tree F v N iso H max wn nn bc big half κ kp quad large
  have r : ((t.m+1-t.n:ℕ):ℤ)=labelledRank t.graph := by
    simpa using netrank_nat t.graph t.connected
  have rs (j) : (t.row.stationRank j:ℤ)=labelledRank (t.row.station j) := by
    simpa [TreeRow.stationRank,External,add_comm] using netrank_nat (t.row.station j) (t.row.networkConnected j)
  rw [labelled_source_rank big,←r] at u h
  refine ⟨.single t,?_,?_,?_,?_⟩
  · rw [CentroidTrees.single_rank]
    exact_mod_cast u
  · rw [CentroidTrees.single_rank]
    have h' : ((m+1-n:ℕ):ℝ)-(t.m+1-t.n:ℕ)≤64016*κ := by exact_mod_cast h
    exact h'.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [CentroidTrees.single_paths,Nat.cast_sum]
    refine paths.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    unfold centerPaths
    linarith [Nat.cast_nonneg (α:=ℝ) (2^(6*centerSize κ))]
  · intro _ j
    have z := bal j
    rw [←rs,labelled_source_rank big] at z
    change 2*t.row.stationRank j ≤ _
    omega

end
end DistinctCycleLengths.Structure
