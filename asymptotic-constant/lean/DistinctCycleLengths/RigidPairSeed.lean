module
public import DistinctCycleLengths.RigidK4Seed
public import DistinctCycleLengths.RigidMenger

/-! A prescribed independent pair is already present in a subdivision of
K₄. The two edges may lie on the same link or on incident links. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

theorem MarkedTripod.arm_edge {F : Skeleton} {mark f : F.Edge} (T : MarkedTripod F mark)
    (i : SeedArm) {a b : Off T.pole} (on : s(a,b)∈(T.tree.arm i).edges) (actual : s(a.val,b.val)=f.val) :
    f∈Set.range T.drawing.edge := by
  obtain ⟨k,h,eq⟩ := (T.tree.arm i).mk_mem_edges_iff_exists.mp on
  let j : Fin (T.d i) := ⟨k,h⟩
  refine ⟨⟨i,j.succ⟩,Subtype.ext ?_⟩
  exact (congrArg (Sym2.map (Subtype.val : Off T.pole → Fin F.n)) eq).trans actual

theorem tripod_with_pair (F : Skeleton) (e f : F.Edge) (indep : disjointEdges F.graph e f) :
    ∃ T : MarkedTripod F e,f∈Set.range T.drawing.edge := by
  obtain ⟨T⟩ := exists_marked_tripod F e
  have e_pole : T.pole∈e.val := T.marked ▸ Sym2.mem_mk_left ..
  let x := f.val.out.1
  let y := f.val.out.2
  have eq : s(x,y)=f.val := f.val.out_eq
  have ax : F.graph.Adj x y := F.graph.mem_edgeSet.mp (eq.symm ▸ f.property)
  have xne : x≠T.pole := fun h => indep T.pole e_pole (h ▸ eq ▸ Sym2.mem_mk_left ..)
  have yne : y≠T.pole := fun h => indep T.pole e_pole (h ▸ eq ▸ Sym2.mem_mk_right ..)
  let x' : Off T.pole := ⟨x,xne⟩
  let y' : Off T.pole := ⟨y,yne⟩
  let H := F.graph.induce (Off T.pole)
  have hc : VertexConnectivity H 2 := vertexConnectivity_delete F.graph F.rigid T.pole
  have bc : T.feet (some false)≠T.feet (some true) := T.feet.injective.ne (by decide)
  obtain ⟨w,wp,on⟩ := path_through_edge hc bc (show H.Adj x' y' from ax)
  have feet : armChoice (T.feet none) (T.feet (some false)) (T.feet (some true))=T.feet := by
    funext z;rcases z with _|(_|_) <;> rfl
  -- Transporting the terminal function also transports the individual paths.
  have keep : ∃ tree' : Tripod H T.feet,∃ i,s(x',y')∈(tree'.arm i).edges := by
    rw [←feet]
    obtain ⟨U,keep⟩ := tripod_from_path (connected H (by decide) hc) (T.feet none) w wp
    exact ⟨U,keep _ on⟩
  obtain ⟨U,i,hi⟩ := keep
  let S : MarkedTripod F e := {T with tree := U}
  exact ⟨S,S.arm_edge i hi eq⟩

theorem pair_k4_subdivision (F : Skeleton) (e f : F.Edge) (indep : disjointEdges F.graph e f) :
    ∃ M : LinkModel F,Fintype.card M.verts=4 ∧
      (∀ x y : M.verts,x≠y → (underlying M.graph).Adj x y) ∧ e∈Set.range M.edge ∧ f∈Set.range M.edge := by
  obtain ⟨T,both⟩ := tripod_with_pair F e f indep
  obtain ⟨C⟩ := T.exists_cross
  exact ⟨C.model,C.order,C.complete,C.contains_mark,C.includes_theta both⟩

end DistinctCycleLengths.RigidApex
