module
public import DistinctCycleLengths.V2KernelDenseSource
public import DistinctCycleLengths.V2ThreeCutKernelReduction
public import DistinctCycleLengths.RigidBlockedTriple

/-! Edge deletion and dense reconstruction on the physical graph,
including the irreducibility of every child of a five-connected graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.Subdivision Mesh.EarCount SimpleGraph RigidApex ThreeCut TwoTrees
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
theorem diagram_girth (d : KernelDiagram) (L : Relabelling d.graph (ends H)) (c : Actual d.graph) :
    3≤c.val.card := by
  have idn e : Sym2.map L.vert (edgeLabel d.graph e)=(L.edge e).val := by
    apply Eq.trans _ (L.edge e).val.out_eq
    exact Sym2.mk_eq_mk_iff.mpr (L.incidence e)
  have inject : Function.Injective (edgeLabel d.graph) := by
    intro e f eq
    exact L.edge.injective (Subtype.ext ((idn e).symm.trans ((congrArg _ eq).trans (idn f))))
  have nl e : (d.graph e).1 ≠ (d.graph e).2 := by
    intro eq
    have adj := ends_adj H (L.edge e)
    have separated := adj.ne
    rcases L.incidence e with ori | ori
    · exact separated (by simp only [onEnds,←ori,eq])
    · have h := congrArg Prod.swap ori
      rw [Prod.swap_swap] at h
      exact separated (by rw [←h];simp [onEnds,eq])
  obtain ⟨_,p,hp,im⟩ := (mem_cycleSets _).mp (image_cycle_walk d.graph nl inject c.property)
  have len := congrArg card im
  simp only [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges,
    card_image_of_injective _ inject] at len
  exact hp.three_le_length.trans_eq len

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
theorem erased_presentation (d : KernelDiagram) (L : Relabelling d.graph (ends H)) (e : Fin d.m) :
    Nonempty (Relabelling (Deletion.erased d.graph e) (ends (eraseEdge H (L.edge e)))) := by
  let tag (f : Deletion.Survives e) : (eraseEdge H (L.edge e)).edgeSet :=
    ⟨(L.edge f.val).val,(edge_survives ..).mpr ⟨(L.edge f.val).property,
      fun eq => f.property (L.edge.injective (Subtype.ext eq))⟩⟩
  have inj : Function.Injective tag := fun _ _ eq =>
    Subtype.ext (L.edge.injective (Subtype.ext (congrArg (fun x : (eraseEdge H (L.edge e)).edgeSet => x.val) eq)))
  have onto : Function.Surjective tag := by
    intro f
    obtain ⟨edge,off⟩ := (edge_survives ..).mp f.property
    let old : H.edgeSet := ⟨f.val,edge⟩
    refine ⟨⟨L.edge.symm old,fun eq => off ?_⟩,Subtype.ext ?_⟩
    · simp [old,←eq]
    · simp [tag,old]
  let perm := Equiv.ofBijective tag ⟨inj,onto⟩
  exact ⟨⟨perm,L.vert,fun f => L.incidence f.val⟩⟩

omit [DecidableEq W] in
theorem simple_dense_step (conn : VertexConnectivity H 3)
    (dense : 3*(Fintype.card W-1)≤Fintype.card H.edgeSet)
    (children : ∀ e : H.edgeSet,BareWeights (ends (eraseEdge H e))) : BareWeights (ends H) := by
  let d := numberedKernel (ends H)
  obtain ⟨L⟩ := numbered_represents (ends H)
  have order := conn.1
  have nv : 1≤Fintype.card W := by omega
  have bound : 3*((Fintype.card W:ℝ)-1)≤Fintype.card H.edgeSet := by
    exact_mod_cast (show 3*(Fintype.card W-1)≤Fintype.card H.edgeSet from dense)
  apply bare_relabelling L
  apply (bare_numbered_iff d).mpr
  apply Deletion.dense_bare d (by change 2≤Fintype.card H.edgeSet;omega) nv _ (diagram_girth H d L) bound
  intro e
  obtain ⟨iso⟩ := erased_presentation H d L e
  exact bare_relabelling iso.symm (children _)

theorem erase_card (e : H.edgeSet) : Fintype.card (eraseEdge H e).edgeSet+1=Fintype.card H.edgeSet := by
  rw [←H.edgeFinset_card,←SimpleGraph.edgeFinset_card]
  have eq : (eraseEdge H e).edgeFinset=H.edgeFinset.erase e.val := by
    ext f
    simp only [mem_edgeFinset,edge_survives,mem_erase]
    tauto
  rw [eq]
  exact card_erase_add_one (H.mem_edgeFinset.mpr e.property)

theorem four_no_three_cut (conn : VertexConnectivity H 4) : NoThreeCut H := by
  intro S inside outside eq
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<S.card)
  obtain ⟨b,hb'⟩ := card_pos.mp (by omega : 0<Sᶜ.card)
  have hb := mem_compl.mp hb'
  let X := cutLabels H S
  have size : X.card=3 := (cutLabels_card H S).trans eq
  have after := connectivity_delete_finset H X 1 (by simpa [size] using conn)
  have cross {u v : W} (hu : u∈S) (hv : v∉S) (edge : H.Adj u v) : s(u,v)∈X := by
    let t : ↥(crossEdges H S Sᶜ) := ⟨(u,v),(cross_mem H).mpr ⟨hu,mem_compl.mpr hv,edge⟩⟩
    exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
  let col (x : W) := decide (x∈S)
  have ok (u : W) (_ : u∉(∅ : Finset W)) (v : W) (_ : v∉(∅ : Finset W))
      (edge : (H.deleteEdges (X:Set (Sym2 W))).Adj u v) : col u=col v := by
    obtain ⟨uv,safe⟩ := deleteEdges_adj.mp edge
    apply decide_eq_decide.mpr
    constructor
    · intro hu;by_contra hv;exact safe (cross hu hv uv)
    · intro hv;by_contra hu;exact safe (Sym2.eq_swap ▸ cross hv hu uv.symm)
  have same := after.2 ∅ (by simp) col ok a (by simp) b (by simp)
  simp [col,ha,hb] at same

/-- The density argument also applies to lower-connectivity parents
whose individual deleted graphs pass these finite connectivity tests. -/
def RobustDeletions : Prop := ∀ e : H.edgeSet, VertexConnectivity (eraseEdge H e) 3 ∧ NoThreeCut (eraseEdge H e)

omit [DecidableRel H.Adj] in
theorem five_robust_deletions (conn : VertexConnectivity H 5) : RobustDeletions H := by
  intro e
  have actual := connectivity_erase_edge H (k:=4) conn e.val.out.1 e.val.out.2
  rw [show s(e.val.out.1,e.val.out.2)=e.val from e.val.out_eq] at actual
  refine ⟨⟨by have := actual.1;omega,fun T size => actual.2 T (by omega)⟩,four_no_three_cut _ actual⟩

end
end DistinctCycleLengths.V2.TwoState.Hull
