module
public import DistinctCycleLengths.RigidEarPins
public import DistinctCycleLengths.RigidAddArc
public import DistinctCycleLengths.RigidBGSmoothEar

/-! Attaching a BG ear extends a prescribed model inside its actual host
and strictly increases the number of embedded segments. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel.Ear
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F} (E : M.Ear)

abbrev extendedGraph := Drawing.withArc (E.pins.splitGraph M.graph) E.srcVertex E.dstVertex

theorem extended_noloop (i) : (E.extendedGraph i).1≠(E.extendedGraph i).2 := by
  rcases i with _| (k|k)
  · exact E.src_ne_dst
  · by_cases h : k∈E.pins.selected <;> simp [extendedGraph,Drawing.withArc,Pins.splitGraph,Pins.endpoint,h,M.noloop]
  · exact Sum.inr_ne_inl

theorem extended_is_rigid : VertexConnectivity (underlying E.extendedGraph) 3 := by
  let K := underlying E.extendedGraph
  have newEdge : K.Adj E.srcVertex E.dstVertex := ⟨E.src_ne_dst,none,Or.inl rfl⟩
  apply bg_connectivity _ _ E.pinLabel M.rigid
  · rintro u v ⟨ne,i,sg⟩ clean
    have old : s(u,v)=M.label i := Sym2.mk_eq_mk_iff.mpr sg
    have uncut : i∉E.pins.selected := fun h => clean ⟨i,h⟩ old.symm
    refine ⟨Sum.inl_injective.ne ne,some (.inl i),?_⟩
    rcases sg with eq|eq
    · apply Or.inl;apply Prod.ext
      · exact congrArg Sum.inl (congrArg Prod.fst eq)
      · simpa [extendedGraph,Drawing.withArc,Pins.splitGraph,Pins.endpoint,uncut] using congrArg (@Sum.inl M.verts E.pins.Pos) (congrArg Prod.snd eq)
    · apply Or.inr;apply Prod.ext
      · simpa [extendedGraph,Drawing.withArc,Pins.splitGraph,Pins.endpoint,uncut] using congrArg (@Sum.inl M.verts E.pins.Pos) (congrArg Prod.fst eq)
      · exact congrArg Sum.inl (congrArg Prod.snd eq)
  · intro j v inside
    change v∈M.label j.val at inside
    rcases Sym2.mem_iff.mp inside with eq|eq <;> subst v
    · refine ⟨Sum.inl_ne_inr,some (.inl j.val),Or.inl ?_⟩
      simp [extendedGraph,Drawing.withArc,Pins.splitGraph,Pins.endpoint,j.property]
    · exact ⟨Sum.inl_ne_inr,some (.inr j),Or.inr rfl⟩
  · intro j
    rcases E.third_at_pin j with ⟨v,good,h⟩|⟨t,good,h⟩
    · refine Or.inl ⟨v,good,?_⟩
      rcases h with ⟨h,k⟩|⟨h,k⟩
      · rw [←h,←k];exact newEdge
      · rw [←h,←k];exact newEdge.symm
    · refine Or.inr ⟨t,good,?_⟩
      rcases h with ⟨h,k⟩|⟨h,k⟩
      · rw [←h,←k];exact newEdge
      · rw [←h,←k];exact newEdge.symm

abbrev expandedDrawing := M.drawing.promote E.pins
def extensionArc : Arc F.graph E.expandedDrawing.old E.expandedDrawing.used
    (E.expandedDrawing.vertex (.inl E.srcVertex)) (E.expandedDrawing.vertex (.inl E.dstVertex)) := by
  obtain ⟨v,e⟩ := M.drawing.promote_ranges E.pins
  change Arc _ _ _ (M.vertex (E.pins.priorNode (.inl E.srcVertex)))
    (M.vertex (E.pins.priorNode (.inl E.dstVertex)))
  rw [v,e,show E.pins.priorNode (.inl E.srcVertex)=E.src from E.recover_location ..,
    show E.pins.priorNode (.inl E.dstVertex)=E.dst from E.recover_location ..];exact E.arc

abbrev extendedDrawing := E.expandedDrawing.addArc E.srcVertex E.dstVertex E.extensionArc
def extended : LinkModel F where
  verts := M.verts ⊕ E.pins.Pos
  links := Option E.pins.Piece
  graph := E.extendedGraph
  noloop := E.extended_noloop
  rigid := E.extended_is_rigid
  inner := Drawing.withLength E.pins.size E.extensionArc.inner
  vertex := E.extendedDrawing.vertex
  edge := E.extendedDrawing.edge
  incidence := E.extendedDrawing.incidence

theorem old_edges : Set.range M.edge ⊆ Set.range E.extended.edge := by
  rintro e ⟨t,rfl⟩
  apply E.expandedDrawing.addArc_contains
  obtain ⟨s,hs⟩ := E.pins.priorEdge_bijective.2 t
  exact ⟨s,congrArg M.edge hs⟩

theorem size_increases : Fintype.card (Seg M.inner)<Fintype.card (Seg E.extended.inner) := by
  have first := Fintype.card_congr (E.pins.splitIso M.graph).edge
  have last := E.expandedDrawing.addArc_size E.srcVertex E.dstVertex E.extensionArc
  change _ < Fintype.card (Seg (Drawing.withLength E.pins.size E.extensionArc.inner))
  omega

end DistinctCycleLengths.RigidApex.LinkModel.Ear
