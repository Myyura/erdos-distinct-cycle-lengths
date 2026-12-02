module
public import DistinctCycleLengths.NumericalTheorem
public import DistinctCycleLengths.BipartiteLimit
public import DistinctCycleLengths.MetricCutoff
public import DistinctCycleLengths.PaperCoverageMesh
public import DistinctCycleLengths.MeshOpenPath
public import DistinctCycleLengths.RigidReduction
public import DistinctCycleLengths.PaperRigidCoverage
public import DistinctCycleLengths.MetricTransfer
import all DistinctCycleLengths.TreeIntegral
public import DistinctCycleLengths.PaperCoverageComponents
public import Mathlib.Topology.Order.LiminfLimsup

/-! Numbered entry points for the packing, rounding, reduction and tree-price
results. Lemma 5.1 and Corollary 6.1 retain their declarations in
`NumericalTheorem` and `BipartiteLimit`. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths
open Finset Filter MeasureTheory Mesh
open scoped Classical BigOperators Topology

/-- Lemma 2.1. At each sufficiently large scale the selected subdivisions
satisfy both copy-count bounds and have mutually disjoint cycle spectra.
The same construction bounds the lower limit over all vertex orders. -/
theorem lemma_2_1 {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (m n : I → ℕ) (G : ∀ i, Edges (m i) (n i)) (u : I → ℝ)
    (conn : ∀ i, connectedOn (G i) univ univ = true) (rankPos : ∀ i, 0 < m i+1-n i)
    (weightPos : ∀ i, 0 < u i) (smooth : ∀ᶠ Q in atTop, PackingGeom.smoothed m n G u Q) :
    (∀ ε : ℝ, 0<ε → ∀ᶠ Q in atTop, ∃ (B : ℕ) (S : Finset (PackingGeom.Outcomes m B)),
      PackingGeom.Realizes m n G S u ε Q ∧ ∀ i, ((S.filter (fun p => p.1=i)).card:ℝ)≤u i*Q) ∧
    (∑ i,u i*((m i+1-n i:ℕ):ℝ))/Real.sqrt (∑ i,u i*(m i:ℝ)) ≤ liminf surplus atTop := by
  have cyclesPos i : (cycles (G i)).Nonempty :=
    (PackingGeom.cycles_nonempty_iff_rank (G i) (conn i)).mpr (rankPos i)
  have hp i : 0<m i := by
    obtain ⟨v,_⟩ := (decide_eq_true_eq.mp (conn i)).1
    have hv := v.isLt
    have h := rankPos i
    omega
  have rankSum : 0 < ∑ i,u i*((m i+1-n i:ℕ):ℝ) :=
    sum_pos (fun i _ => mul_pos (weightPos i) (Nat.cast_pos.mpr (rankPos i))) univ_nonempty
  have edgeSum : 0 < ∑ i,u i*(m i:ℝ) :=
    sum_pos (fun i _ => mul_pos (weightPos i) (Nat.cast_pos.mpr (hp i))) univ_nonempty
  have selections := PackingGeom.selections_of_smoothed m n G u (fun i => (weightPos i).le) cyclesPos smooth
  refine ⟨fun _ h => PackingGeom.select_subdivisions m n G u (fun i => (weightPos i).le) cyclesPos smooth h,?_⟩
  rw [(show Tendsto surplus atTop (𝓝 sharpCoefficient) from theorem_1_1).liminf_eq]
  exact PackingGeom.coefficient_of_selections m n G conn rankPos selections rankSum edgeSum

/-- Each selected outcome is an actual simple subdivision, including when the
source has loops or parallel links. The cycle sets are disjoint across copies,
and the total edge count is the selection's exact bill. -/
theorem lemma_2_1_realization {I : Type*} [Fintype I] [DecidableEq I]
    (m n : I → ℕ) (G : ∀ i,Edges (m i) (n i)) (conn : ∀ i,connectedOn (G i) univ univ=true)
    {B Q : ℕ} {S : Finset (PackingGeom.Outcomes m B)} {u : I → ℝ} {ε : ℝ}
    (selected : PackingGeom.Realizes m n G S u ε Q) :
    let H (p : ↥S) := Subdivision.simpleModel (Subdivision.unitGraph (G p.val.1) (fun e => (p.val.2 e).val))
    (∀ p, (H p).Connected ∧ DistinctLengths (H p)) ∧
    (∀ p q : ↥S,p≠q → Disjoint (cycleLengths (H p)) (cycleLengths (H q))) ∧
    (∑ p, edgeCount (H p)) = ∑ p∈S,PackingGeom.bill m p := by
  let d (p : ↥S) := fun e => (p.val.2 e).val
  let H (p : ↥S) := Subdivision.simpleModel (Subdivision.unitGraph (G p.val.1) (d p))
  have info (p : ↥S) : (H p).Connected ∧ DistinctLengths (H p) ∧
      edgeCount (H p)=PackingGeom.bill m p.val ∧ cycleLengths (H p) ⊆ ↑(PackingGeom.slotsNat m n G p.val) := by
    have good := selected.1 p.val p.property
    have long (e) : 2 ≤ d p e := by have l := good.1 e;change 3 ≤ d p e+1 at l;omega
    obtain ⟨lo,inj⟩ := Subdivision.unitGraph_simple (G p.val.1) (d p) long
    obtain ⟨cost,legal,spec⟩ := Subdivision.subdivision_model (G p.val.1) (d p) lo inj good.2
    exact ⟨Subdivision.unitGraph_connected _ _ (conn _),legal,cost,spec⟩
  refine ⟨fun p => ⟨(info p).1,(info p).2.1⟩,fun p q ne => ?_,?_⟩
  · have dis := selected.2.1 p.property q.property (fun eq => ne (Subtype.ext eq))
    exact (Finset.disjoint_coe.mpr dis).mono (info p).2.2.2 (info q).2.2.2
  · change (∑ p : ↥S,edgeCount (H p))=_
    simp_rw [(info _).2.2.1]
    exact sum_coe_sort S (PackingGeom.bill m)

/-- The last clause of Lemma 2.1, the unit raw-capacity sufficient condition. -/
alias lemma_2_1_raw_capacity := PackingGeom.smoothed_of_raw

/-- Lemma 3.1. The two counts refer to simple cycles and simple terminal paths
in the same labelled cyclic block, including loops and parallel-edge blocks. -/
theorem lemma_3_1 {m n : ℕ} (G : Edges m n) (block : isCyclicBlock G = true) :
    (m+1-n)*((m+1-n)+1)/2 ≤ (cycles G).card ∧
    ∀ u v : Fin n, u≠v → (m+1-n)+1 ≤ (EarCount.pathSets G u v).card :=
  ⟨EarCount.cyclic_block_cycle_count G block,fun u v => EarCount.cyclic_block_path_count G u v block⟩

/-- Lemma 3.2. The square efficiency bound and the actual family of metric blocks. -/
theorem lemma_3_2 {n k : ℕ} {H : SimpleGraph (Fin n)} (conn : H.Connected)
    (distinct : DistinctLengths H) (rpos : 0 < rank H) (hk : 4≤k) :
    let γ := (rank H:ℝ)^2/edgeCount H
    γ≤4 ∧ ∃ F : MetricFamily (Cutoff.Small (Subdivision.labelsOf H) k),
      F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      (∀ i, isCyclicBlock (F.graph i) = true) ∧ (∀ i, (cycles (F.graph i)).card≤k^2) ∧
      γ-(2*γ+8*Real.log k+4)/k ≤ 2*F.integratedRank-F.integratedCost := by
  have hn : 0<n := (Classical.choice conn.nonempty).isLt.trans_le' (Nat.zero_le _)
  have hm : 0<edgeCount H := by unfold rank at rpos; omega
  exact ⟨Cutoff.seed_square_le_four conn distinct hm,Cutoff.grid_cut_blocks conn distinct rpos hk⟩

/-- Lemma 3.3, feasible mesh masses and the positive-profit support bound.
The sums cover arbitrary summable collections of finite graph types. -/
alias lemma_3_3 := Poisson.rounding_arbitrary_graphs
alias lemma_3_3_connected := Poisson.rounding_with_cycle_maps
alias lemma_3_3_value := Poisson.mesh_rounding_of_hasSum

/-- Every active column in one sample has a common cycle injection for all
lengths and binary ranks. The same multiplicities pay the sample's rank and
edge bill and respect its slot counts. -/
alias lemma_3_3_sample := Mesh.sample_ranked_rows

/-- Lemma 4.2, including the exact Euler-rank loss after the network pruning. -/
alias lemma_4_2 := RigidApex.rigid_apex_reduction

open TwoTrees Mesh.Subdivision in
/-- Lemma 4.5. Independently selected zero edges can be contracted in either
input tree and the output tree. The resulting graphs have equal total length
and Euler rank, and each output cycle has a distinct length-preserving lift.
Taking all three sets empty specializes to the uncontracted graphs. -/
theorem lemma_4_5 {A V I : Type*} {B W : I → Type*} [Fintype A] [Fintype V] [Fintype I]
    [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
    (tree : A→V×V) (site : I→V) (station : (i : I)→B i→External (W i) × External (W i))
    (forest : Forest tree) (root : V) (conn : ∀ v w,cl tree v=cl tree w)
    (size : Fintype.card V = Fintype.card A+1) (l r : A→ℝ) (cost : Private B→ℝ)
    (L R Z : Finset A) (zl : ∀e∈L,l e=0) (zr : ∀e∈R,r e=0) (zz : ∀e∈Z,l e+r e=0) :
    (∑ e∈univ\inZero L R,inLength l r cost e) = (∑ e∈univ\treeZero Z,outLength l r cost e) ∧
    quotientGraphRank (contractedGraph (original tree site station) (inZero L R)) =
      quotientGraphRank (contractedGraph (collapsed tree site station) (treeZero Z)) ∧
    ∃ lift : {S : Finset (OutE A B) // Disjoint S (treeZero Z) ∧
          Cycle (shrink (collapsed tree site station) (treeZero Z)) S} →
        {T : Finset (InE A B) // Disjoint T (inZero L R) ∧
          Cycle (shrink (original tree site station) (inZero L R)) T},
      Function.Injective lift ∧ ∀ S, ∑ e∈(lift S).val,inLength l r cost e =
        ∑ e∈S.val,outLength l r cost e :=
  ⟨zero_contraction_total_length l r cost L R Z zl zr zz,
   zero_contraction_rank tree site station forest root conn size L R Z,
   independent_contractions tree site station forest l r cost L R Z zl zr zz⟩

/-- Lemma 5.2, all three clauses for the inverse-length spanning-tree law. -/
alias lemma_5_2 := MetricTrees.weighted_tree

/-- Corollary 5.3, the cycle-price inequality on all components. -/
alias corollary_5_3_price := Subdivision.metric_tree_price_components

/-- The cycle price for a single labelled graph, including disconnected inputs. -/
alias corollary_5_3_graph := Cutoff.metric_price_all

/-- Corollary 5.3, the exact integrated price and its bound on the sharp constant. -/
theorem corollary_5_3 :
    sharpCoefficient^2 ≤ (∫ t : ℝ in Set.Ioi 0, TreeBound.treePrice t) ∧
    (∫ t : ℝ in Set.Ioi 0, TreeBound.treePrice t) =
      2+2*Real.exp 2*(∫ u : ℝ in Set.Ioi 2,Real.exp (-u)/u) ∧
    TreeBound.treeIntegralConstant < 3 := by
  have hp : 0≤sharpCoefficient := (Real.sqrt_nonneg 2).trans sqrt_two_le_coefficient
  have hi : 0≤TreeBound.treeIntegralConstant := by
    rw [←TreeBound.treePrice_integral]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ => TreeBound.treePrice_nonneg t
  have h := pow_le_pow_left₀ hp SpanningTree.sharpCoefficient_tree_upper.1 2
  rw [Real.sq_sqrt hi] at h
  rw [TreeBound.treePrice_integral]
  exact ⟨h,rfl,TreeBound.treeIntegralConstant_lt.trans (by norm_num)⟩

end DistinctCycleLengths
