module
public import DistinctCycleLengths.RigidBGArc

/-! Legal ends of an ear are different branch vertices, or a private
vertex and a point outside the parallel class and its two poles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

def compatible (a b : M.Node) : Prop :=
  a≠b ∧ (∀ i j,a=.inr ⟨i,j⟩ → M.away (M.label i) b) ∧
        (∀ i j,b=.inr ⟨i,j⟩ → M.away (M.label i) a)

structure Ear (M : LinkModel F) where
  src : M.Node
  dst : M.Node
  legal : M.compatible src dst
  arc : Arc F.graph M.drawing.old M.drawing.used (M.vertex src) (M.vertex dst)

theorem long_compatible {x y : M.Node} {i : M.links} (hx : M.inLink (M.label i) x)
    (hy : M.away (M.label i) y) : M.compatible x y := by
  rcases x with v|⟨j,p⟩
  · exact hx.elim
  change M.label j=M.label i at hx
  constructor
  · rintro rfl
    exact hy hx
  · constructor
    · rintro k q eq
      cases eq;exact hx ▸ hy
    · rintro k q rfl
      change M.label j≠M.label k
      exact fun eq => hy (eq.symm.trans hx)

private theorem segment_tags (s : Seg M.inner) (q : Sym2 M.verts) :
    (M.inLink q (segments M.graph M.inner s).1 ∨ M.inLink q (segments M.graph M.inner s).2 → M.label s.1=q) ∧
    (M.label s.1=q → ¬M.away q (segments M.graph M.inner s).1 ∧ ¬M.away q (segments M.graph M.inner s).2) := by
  rcases s with ⟨i,k⟩
  constructor
  · rintro (left|right)
    · cases k using Fin.cases
      · exact left.elim
      · exact left
    · cases k using Fin.lastCases
      · simp [segments,inLink] at right
      · simpa [segments,inLink] using right
  · rintro rfl
    constructor
    · cases k using Fin.cases
      · exact fun h => h (Sym2.mem_mk_left ..)
      · exact fun h => h rfl
    · cases k using Fin.lastCases
      · simp [segments,away,label,Sym2.mem_iff]
      · simp [segments,away]

theorem long_chord_unused {x y : M.Node} {i : M.links} (hx : M.inLink (M.label i) x)
    (hy : M.away (M.label i) y) : s(M.vertex x,M.vertex y) ∉ M.drawing.used := by
  rintro ⟨s,hit⟩
  have eq := (M.incidence s).trans hit
  obtain ⟨f,g⟩|⟨g,f⟩ := Sym2.eq_iff.mp eq
  · have align := M.segment_tags s (M.label i)
    have h := align.1 (Or.inl (M.vertex.injective f ▸ hx))
    exact (align.2 h).2 (M.vertex.injective g ▸ hy)
  · have align := M.segment_tags s (M.label i)
    have h := align.1 (Or.inr (M.vertex.injective f ▸ hx))
    exact (align.2 h).1 (M.vertex.injective g ▸ hy)

theorem ear_from_link (i : M.links) (long : 0<M.inner i) : ∃ E : M.Ear,M.inLink (M.label i) E.src := by
  obtain ⟨a,b,ha,hb,w,path,outer⟩ := M.long_ear i long
  have good := M.long_compatible ha hb
  have free (x) (hx : x∈w.support) (used : x∈M.drawing.old) : x=M.vertex a ∨ x=M.vertex b := by
    obtain ⟨t,rfl⟩ := used
    exact (outer t hx).imp (congrArg M.vertex) (congrArg M.vertex)
  obtain ⟨A⟩ := Arc.of_walk w path (M.vertex.injective.ne good.1) free M.drawing.endpoints_used
    (fun _ => M.long_chord_unused ha hb)
  exact ⟨⟨a,b,good,A⟩,ha⟩

theorem ear_of_long (i : M.links) (long : 0<M.inner i) : Nonempty M.Ear :=
  ⟨(M.ear_from_link i long).choose⟩

end DistinctCycleLengths.RigidApex.LinkModel
