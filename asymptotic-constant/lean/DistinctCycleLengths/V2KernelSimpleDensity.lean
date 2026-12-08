module
public import DistinctCycleLengths.V2KernelDenseConstituents

/-! Between two-sums the same pair of vertices can carry parallel
edges. Counting distinct unordered endpoint pairs makes the lower
density defect stable also at parallel restorations. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Structure RigidApex
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E V F U : Type} {g : E → V × V} {h : F → U × U}

/-- Loops are absent in the applications. Parallel edges count once. -/
def endpointPairs [Fintype E] (g : E → V × V) := univ.image (edgeTag g)

theorem mem_endpointPairs [Fintype E] (p : Sym2 V) : p∈endpointPairs g ↔ ∃ e,edgeTag g e=p := by
  simp [endpointPairs]

def simpleDefect [Fintype E] [Fintype V] (g : E → V × V) : ℤ :=
  3*((Fintype.card V:ℤ)-1)-(endpointPairs g).card

theorem simpleDefect_of_injective [Fintype E] [Fintype V] (single : Function.Injective (edgeTag g)) :
    simpleDefect g=densityDefect g := by
  simp only [simpleDefect,densityDefect,endpointPairs,card_image_of_injective _ single,card_univ]

theorem simpleDefect_relabelling [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (L : Relabelling g h) : simpleDefect g=simpleDefect h := by
  have eq : (endpointPairs g).image (Sym2.map L.vert)=endpointPairs h := by
    ext p
    constructor
    · rintro t
      obtain ⟨_,z,rfl⟩ := mem_image.mp t
      obtain ⟨e,_,rfl⟩ := mem_image.mp z
      exact mem_image.mpr ⟨L.edge e,mem_univ _,(Sym2.mk_eq_mk_iff.mpr (L.incidence e)).symm⟩
    · rintro t
      obtain ⟨f,_,rfl⟩ := mem_image.mp t
      obtain ⟨e,rfl⟩ := L.edge.surjective f
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ e),Sym2.mk_eq_mk_iff.mpr (L.incidence e)⟩
  rw [simpleDefect,simpleDefect,←eq,card_image_of_injective _ (Sym2.map.injective L.vert.injective),
    Fintype.card_congr L.vert]

theorem simpleDefect_ends {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] :
    simpleDefect (ends G)=densityDefect (ends G) :=
  simpleDefect_of_injective (fun e f eq =>
    Subtype.ext (e.val.out_eq.symm.trans (eq.trans f.val.out_eq)))

/-- Both augmented shores contain the unordered pole pair. Their projected
endpoint sets cover the parent, with an overlap of at least one pair. -/
theorem two_sum_simpleDefect [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (D : PhysicalSplit g) :
    simpleDefect D.leftEnds+simpleDefect D.rightEnds-2 ≤ simpleDefect g := by
  let L := (endpointPairs D.leftEnds).image (Sym2.map (Subtype.val : ↥D.left.verts → V))
  let R := (endpointPairs D.rightEnds).image (Sym2.map (Subtype.val : ↥D.right.verts → V))
  have contain : endpointPairs g ⊆ L∪R := by
    intro p hp
    obtain ⟨e,rfl⟩ := (mem_endpointPairs _).mp hp
    have cover : e∈D.left.edges∪D.right.edges := D.edgeCover ▸ mem_univ e
    rcases mem_union.mp cover with le|ri
    · apply mem_union_left
      exact mem_image.mpr ⟨_,(mem_endpointPairs _).mpr ⟨some (⟨e,le⟩ : ↥D.left.edges),rfl⟩,rfl⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨_,(mem_endpointPairs _).mpr ⟨some (⟨e,ri⟩ : ↥D.right.edges),rfl⟩,rfl⟩
  have common : s(D.a,D.b)∈L∩R := by
    apply mem_inter.mpr
    exact ⟨mem_image.mpr ⟨_,(mem_endpointPairs _).mpr ⟨(none : Option ↥D.left.edges),rfl⟩,rfl⟩,
      mem_image.mpr ⟨_,(mem_endpointPairs _).mpr ⟨(none : Option ↥D.right.edges),rfl⟩,rfl⟩⟩
  have overlap : 0<(L∩R).card := card_pos.mpr ⟨_,common⟩
  have inc := card_le_card contain
  have count := card_union_add_card_inter L R
  have lc : L.card=(endpointPairs D.leftEnds).card := card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have rc : R.card=(endpointPairs D.rightEnds).card := card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have verts := card_union_add_card_inter D.left.verts D.right.verts
  rw [D.cover,D.shared,card_univ,card_pair D.distinct] at verts
  simp only [simpleDefect,Fintype.card_coe]
  change _+ (3*((D.right.verts.card:ℤ)-1)-_) - 2 ≤ _
  omega

end
end DistinctCycleLengths.V2.TwoState.Hull
