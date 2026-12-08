module
public import DistinctCycleLengths.RigidBGLast
public import DistinctCycleLengths.RigidLinkOrientation
public import DistinctCycleLengths.StructureSimpleCenter

/-! Normalising the last proper BG subdivision gives a removable edge in
the standard deletion-and-smoothing sense, without a condition on the
orientations of the surviving links. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open Finset SimpleGraph Mesh.Subdivision TwoTrees Structure
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

def normalCore : Skeleton :=
  ⟨_,(underlying M.graph).comap (Fintype.equivFin M.verts).symm,
    connectivity_comap_equiv _ _ M.rigid⟩

def normalTag (i : M.links) : M.normalCore.Edge :=
  let l := Fintype.equivFin M.verts
  ⟨s(l (M.graph i).1,l (M.graph i).2),by
    change (underlying M.graph).Adj (l.symm (l (M.graph i).1)) (l.symm (l (M.graph i).2))
    simp only [Equiv.symm_apply_apply]
    exact ⟨M.noloop i,i,Or.inl rfl⟩⟩

theorem normalTag_surjective : Function.Surjective M.normalTag := by
  intro q
  let l := Fintype.equivFin M.verts
  let x := q.val.out.1;let y := q.val.out.2
  have eq : s(x,y)=q.val := q.val.out_eq
  have adj : M.normalCore.graph.Adj x y := M.normalCore.graph.mem_edgeSet.mp (eq.symm ▸ q.property)
  obtain ⟨_,i,ih⟩ := adj
  refine ⟨i,Subtype.ext ?_⟩
  change s(l (M.graph i).1,l (M.graph i).2)=q.val
  rw [←eq];rcases ih with h|h
  · exact Sym2.eq_iff.mpr (Or.inl ⟨l.eq_symm_apply.mp (congrArg Prod.fst h).symm,
      l.eq_symm_apply.mp (congrArg Prod.snd h).symm⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨l.eq_symm_apply.mp (congrArg Prod.snd h).symm,
      l.eq_symm_apply.mp (congrArg Prod.fst h).symm⟩)

def normalEnds (i : M.links) := ends M.normalCore.graph (M.normalTag i)
abbrev denormal := (Fintype.equivFin M.verts).symm

theorem norm_ends (i : M.links) : SameEnds (onEnds M.denormal (M.normalEnds i)) (M.graph i) := by
  apply Sym2.mk_eq_mk_iff.mp
  have eq : s((M.normalEnds i).1,(M.normalEnds i).2)=(M.normalTag i).val := (M.normalTag i).val.out_eq
  have mine := congrArg (Sym2.map M.denormal) eq
  let l := Fintype.equivFin M.verts
  change s(l.symm (M.normalEnds i).1,l.symm (M.normalEnds i).2)=s(l.symm (l (M.graph i).1),l.symm (l (M.graph i).2)) at mine
  change s(l.symm (M.normalEnds i).1,l.symm (M.normalEnds i).2)=s((M.graph i).1,(M.graph i).2)
  simpa only [Equiv.symm_apply_apply] using mine

def afterDeletion {e : F.Edge} (last : LastEdge M e) : SmoothedDeletion F e := by
  let g := M.normalEnds
  let h := M.graph
  let v := M.denormal
  let flip := flipSeg g h v M.inner
  let turn := flipNode g h v M.inner
  let surv (s : Seg M.inner) : (eraseEdge F.graph e).edgeSet := ⟨(M.edge s).val,
    (edge_survives ..).mpr ⟨(M.edge s).property,fun eq =>
      (last.only_missing _).mp ⟨s,rfl⟩ (Subtype.ext eq)⟩⟩
  have bij : Function.Bijective surv := by
    constructor
    · exact fun s t eq => M.edge.injective (Subtype.ext (congrArg (fun z : (eraseEdge F.graph e).edgeSet => z.val) eq))
    · intro f
      have mem := (edge_survives ..).mp f.property
      let orig : F.Edge := ⟨f.val,mem.1⟩
      obtain ⟨s,hit⟩ := (last.only_missing orig).mpr (fun eq => mem.2 (congrArg Subtype.val eq))
      exact ⟨s,Subtype.ext (congrArg (fun z : F.Edge => z.val) hit)⟩
  refine ⟨M.normalCore,M.links,M.normalTag,M.normalTag_surjective,M.inner,
    turn.trans (Equiv.ofBijective M.vertex ⟨M.vertex.injective,last.cover⟩),flip.trans (Equiv.ofBijective surv bij),?_⟩
  intro s
  have eq := Sym2.mk_eq_mk_iff.mpr (oriented_segments g h v M.inner M.norm_ends s)
  have changeV := congrArg (Sym2.map M.vertex) eq
  exact changeV.trans (M.incidence (flip s))

theorem removable_outside_mark (mark : F.Edge) (included : mark∈Set.range M.edge)
    (proper : ¬Function.Surjective M.edge) :
    ∃ e : F.Edge,e≠mark ∧ Removable F e := by
  obtain ⟨D,e,ne,last⟩ := M.last_edge_avoiding mark included proper
  exact ⟨e,ne,⟨D.afterDeletion last⟩⟩

end DistinctCycleLengths.RigidApex.LinkModel
