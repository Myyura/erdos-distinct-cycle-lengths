module
public import DistinctCycleLengths.CentroidLargeRim
public import DistinctCycleLengths.StructureEmbeddedTree

/-! Large simple rigid centroids return one connected tree with actual private
stations. The endpoints, individual source edge labels, terminal-path budget,
and Euler rank lost by pruning are all part of the conclusion. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision SimpleGraph
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} {G : Edges m n} (F : Skeleton) (v : Fin F.n)
variable {B W : ApexLabels F.graph v → Type*} [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable (N : (i : ApexLabels F.graph v) → B i → External (W i) × External (W i))
variable (iso : EndpointIso (expand (rim F v) N) G)

include iso in
/-- The rank lost by pruning is bounded independently of the source rank. -/
theorem large_centroid_tree (H : DeletionInputs) (max : F.graph.degree v=RigidApex.maxDegree F.graph)
    (hN : ∀ i,Whole (N i)) (nl : ∀ i e,(N i e).1 ≠ (N i e).2)
    (bic : ∀ i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
    (big : 3≤m+1-n) (half : ∀ i,2*labelledRank (N i) ≤ labelledRank G-1)
    (K : ℝ) (K0 : 0≤K) (cap : ((cycles G).card:ℝ)≤K*((m+1-n:ℕ):ℝ)^2)
    (large : 1024*(K+64000*K+1) ≤ (sizeRank F.graph:ℝ)) :
    ∃ t : EmbeddedTree G, (labelledRank G:ℝ) - labelledRank t.graph ≤ 64016*K ∧
      labelledRank t.graph ≤ labelledRank G ∧
      (∑ i,((terminalPaths t.row.station i).card:ℝ)) ≤ 8*K*(m+1-n:ℕ) ∧
      ∀ i,2*labelledRank (t.row.station i) ≤ labelledRank G-1 := by
  classical
  obtain ⟨ha,hn,hp⟩ := large_rim_counts F v N iso H max hN nl bic big half K K0 cap large
  let Y := Deleted F.graph v
  let site := apexSite F.graph v
  obtain ⟨_,_,_,⟨T,sub,ht⟩,_,pruning⟩ := rigid_apex_reduction F.graph v F.rigid N hN
  obtain ⟨_,⟨d,havepath⟩,keep⟩ := pruning T sub ht
  let p (e) := (havepath e).some
  obtain ⟨con,ei,vi,inc,loss⟩ := keep d p
  let t0 := segments (ends T) d
  let site0 := fun i => (Sum.inl (site i) : Node (Off v) d)
  let S := fun i => N (.inr i)
  have c0 : Whole t0 := full_subdivision _ _ (whole_ends T ht.connected)
  have tc := ht.card_edgeFinset
  rw [T.edgeFinset_card] at tc
  have size : Fintype.card (Seg d)+1=Fintype.card (Node (Off v) d) := by
    simp [Seg,Node,Fintype.card_sigma,sum_add_distrib]
    simp at tc
    omega
  let l := labelled_tree_row t0 site0 S c0 size (fun i => hN (.inr i))
  let e : OutE (Seg d) (Spokes Y B) ↪ Fin m := (⟨keepEdges sub N p,ei⟩ : _ ↪ _).trans iso.edge.toEmbedding
  let w : OutV (Node (Off v) d) (Spokes Y W) ↪ Fin n :=
    (⟨keepVertices sub N p,vi⟩ : _ ↪ _).trans iso.vertex.toEmbedding
  have ends (a) : SameEnds (onEnds w (collapsed t0 site0 S a)) (G (e a)) := by
    rw [show G (e a) = onEnds iso.vertex (expand (rim F v) N (keepEdges sub N p a))
      from (iso.incidence _).symm]
    rcases inc a with eq|eq
    · exact Or.inl (congrArg (onEnds iso.vertex) eq)
    · exact Or.inr (congrArg (onEnds iso.vertex) eq)
  let t := l.embed con e w ends (fun i => nl (.inr i)) (fun i => bic (.inr i))
  have degree := rank_ge_degree F.graph F.rigid v
  rw [rank_eq_cast F.graph F.rigid,max] at degree
  have ar : RigidApex.rank F.graph - F.graph.degree v + 1 = (apexNumber F.graph : ℤ) := by
    rw [rank_eq_cast F.graph F.rigid,max]
    unfold apexNumber
    omega
  rw [ar] at loss
  have lr : labelledRank (pruned Y T site N d) = labelledRank t.graph := l.iso.rank_eq
  have gr : labelledRank (expand (rim F v) N) = labelledRank G := iso.rank_eq
  rw [gr,lr] at loss
  have realLoss : (labelledRank G:ℝ) - labelledRank t.graph =
      (apexNumber F.graph:ℝ) + ∑ i : Y.edgeSet,(labelledRank (N (.inl i)):ℝ) := by exact_mod_cast loss
  refine ⟨t,by linarith only [realLoss,ha,hn],?_,?_,?_⟩
  · apply sub_nonneg.mp
    rw [loss]
    exact add_nonneg (Int.natCast_nonneg _) (sum_nonneg (fun i _ => netrank_nonnegative _ (hN (.inl i))))
  · change (∑ i,((terminalPaths l.row.station i).card:ℝ)) ≤ _
    simp_rw [l.path_count]
    exact (l.index.sum_comp (fun i => ((terminalPaths S i).card:ℝ))).le.trans hp
  · intro i
    change 2*labelledRank (l.row.station i) ≤ _
    rw [←(l.networkIso i).rank_eq]
    exact half (.inr (l.index i))

end DistinctCycleLengths.Structure
