module
public import DistinctCycleLengths.StationInternalCycles
public import DistinctCycleLengths.StationBlockEdges
public import DistinctCycleLengths.RigidPathCount
public import DistinctCycleLengths.RigidAdjacent
public import DistinctCycleLengths.CentroidRimVariations

/-! A path between two distinct rim sites can be forced through any given
rim edge. Thus every nonreference base-network choice can be combined
with independently chosen paths at the two spokes. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.EarCount Mesh.Subdivision MetricTrees RigidApex Stations TwoTrees
open scoped Classical symmDiff

private theorem edge_on_terminal_path {m n : ℕ} (G : Edges m n) (block : isCyclicBlock G=true)
    (u v : Fin n) (uv : u≠v) (e : Fin m) : ∃ P∈pathSets G u v,e∈P := by
  have off := block_erase_spans G block e
  obtain ⟨T,hT,sub⟩ := exists_tree_subset G off
  obtain ⟨C,⟨hc,eq⟩,_⟩ := tree_exchange_cycle G hT (show e∉T from fun he => (notMem_erase _ _ (sub he)))
  have hit : e∈C := (mem_sdiff.mp (show e∈C\T from eq.symm ▸ mem_singleton_self e)).1
  have conn : spans G univ := by simpa [spans] using block_connected block
  obtain ⟨p,hp,q,hq,_,diff⟩ := cycle_as_path_pair G u v uv (addClosingEdge_block G u v block uv) conn hc
  rw [← diff] at hit
  exact (mem_symmDiff.mp hit).elim (fun h => ⟨p,hp,h.1⟩) (fun h => ⟨q,hq,h.1⟩)

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (Y : SimpleGraph V) [DecidableRel Y.Adj]

theorem paths_cover_edge (bic : VertexConnectivity Y 2) {a b : V} (ne : a≠b) (e : Y.edgeSet) :
    ∃ s∈allPaths (ends Y) a b,e∈s := by
  let i := Fintype.equivFin Y.edgeSet
  let j := Fintype.equivFin V
  let G := labelled i j (ends Y)
  obtain ⟨s,hs,hit⟩ := edge_on_terminal_path G (simple_cyclic_block Y i j bic) (j a) (j b) (j.injective.ne ne) (i e)
  let z := s.map i.symm.toEmbedding
  have recover : z.map i.toEmbedding=s := by ext a; simp [z]
  refine ⟨z,mem_filter.mpr ⟨mem_univ _,(path_relabel i j _ _ _ z).mp ?_⟩,?_⟩
  · rw [recover]
    exact (mem_filter.mp hs).2
  · exact mem_map.mpr ⟨i e,hit, i.symm_apply_apply e⟩

private theorem sum_path_choices {E : Type*} [Fintype E] [DecidableEq E] (paths : Finset (Finset E))
    (n p : E → ℕ) (enough : ∀ e,n e+1≤p e) (ne : paths.Nonempty)
    (cover : ∀ e,∃ s∈paths,e∈s) :
    1+(∑ e,n e) ≤ ∑ s∈paths,∏ e∈s,p e := by
  have per (s : Finset E) : 1+(∑ e∈s,n e) ≤ ∏ e∈s,p e := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s off ih =>
      rw [sum_insert off,prod_insert off]
      have v := Nat.mul_le_mul (enough e) ih
      nlinarith only [v,Nat.zero_le (n e*(∑ f∈s,n f))]
  have lower := sum_le_sum (s:=paths) (fun s _ => per s)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at lower
  have mass : (∑ e,n e) ≤ ∑ s∈paths,∑ e∈s,n e := by
    let owner (e : E) := (cover e).choose
    have owned (e) := (cover e).choose_spec
    rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=paths) (g:=owner) (fun e _ => (owned e).1) n]
    apply sum_le_sum
    intro s hs
    exact sum_le_sum_of_subset (fun e he => (mem_filter.mp he).2 ▸ (owned e).2)
  change paths.card + _ ≤ _ at lower
  exact (Nat.add_le_add (card_pos.mpr ne) mass).trans lower

variable (site : I → V) (inj : Function.Injective site) (bic : VertexConnectivity Y 2)
variable {B W : Y.edgeSet ⊕ I → Type*} [∀ i,Fintype (B i)] [∀ i,DecidableEq (W i)]
variable (N : (i : Y.edgeSet ⊕ I) → B i → External (W i) × External (W i))

include inj bic in
theorem two_spoke_choices (n : Y.edgeSet→ℕ)
    (enough : ∀ e,n e+1 ≤ (terminalPaths N (.inl e)).card) :
    (1+∑ e,n e) *
      (∑ t∈(univ : Finset I).powersetCard 2, ∏ i∈t,(terminalPaths N (.inr i)).card) ≤
      (allCycles (expand (skeleton Y site) N)).card := by
  let pairs := (univ : Finset I).powersetCard 2
  have choice (z : ↥pairs) : ∃ i j : I,i≠j ∧ z.val={i,j} := card_eq_two.mp (mem_powersetCard.mp z.property).2
  choose a b ne eq using choice
  let paths (z : ↥pairs) := allPaths (ends Y) (site (a z)) (site (b z))
  have nonempty (z) : (paths z).Nonempty := card_pos.mp ((show 0 < (Y.edgeFinset.card+1-Fintype.card V)+1 by omega).trans_le
    (simple_paths_lower Y bic (inj.ne (ne z))))
  let count (e : Y.edgeSet ⊕ I) := (terminalPaths N e).card
  let lift (z : (t : ↥pairs) × ↥(paths t)) := z.2.val.disjSum z.1.val
  have valid (z) : lift z ∈ allCycles (skeleton Y site) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change Cycle _ (z.2.val.disjSum z.1.val)
    rw [eq z.1]
    exact close_spokes Y site (inj.ne (ne z.1)) (mem_filter.mp z.2.property).2
  have unique : Function.Injective lift := by
    rintro ⟨t,x⟩ ⟨u,y⟩ same
    have tu : t=u := Subtype.ext (by simpa [lift] using congrArg Finset.toRight same)
    subst u
    congr 1
    exact Subtype.ext (by simpa [lift] using congrArg Finset.toLeft same)
  rw [← sum_coe_sort pairs,mul_sum]
  apply le_trans _ (count_path_lifts (skeleton Y site) N)
  calc
    _ ≤ ∑ t : ↥pairs,(∑ s∈paths t,∏ e∈s,count (.inl e))*(∏ i∈t.val,count (.inr i)) :=
      sum_le_sum (fun t _ => Nat.mul_le_mul_right _ (sum_path_choices _ n _ enough (nonempty t)
        (paths_cover_edge Y bic (inj.ne (ne t)))))
    _ = ∑ z : (t : ↥pairs) × ↥(paths t), ∏ e∈lift z,count e := by
      rw [Fintype.sum_sigma' (fun (t : ↥pairs) (s : ↥(paths t)) => ∏ e∈lift ⟨t,s⟩,count e)]
      apply sum_congr rfl
      intro t _
      rw [sum_mul,← sum_coe_sort]
      apply sum_congr rfl
      intro x _
      exact (prod_disjSum ..).symm
    _ ≤ _ := by
      rw [← sum_image (f:=fun s => ∏ e∈s,count e) (fun x _ y _ eq => unique eq)]
      exact sum_le_sum_of_subset (fun s hs => by obtain ⟨z,_,rfl⟩ := mem_image.mp hs; exact valid z)

end DistinctCycleLengths.Structure
