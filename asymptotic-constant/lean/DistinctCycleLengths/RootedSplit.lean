module
public import DistinctCycleLengths.RootedSplitFibres

/-! A recursive two-sum cut can be oriented toward any parent mark.
The opposite side is parsed first and fills the virtual child of the
retained side. Its expansion is isomorphic to the original network. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] {g : I→X×X}
variable (D : TwoSplit g) (bi : BiconnectedOn g univ univ)
variable (left : HoleRule D.leftEnds) (right : HoleRule D.rightEnds)
variable {B W : I→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
variable (M : (i : I)→B i→External (W i)×External (W i))

include bi left right in
theorem split_at_mark {t : I} (ht : t∈D.left.edges)
    (he : IsEmpty (B t)) (hw : IsEmpty (W t))
    (child : ∀i,i≠t → Nonempty (Parsed (M i) (.inl false) (.inl true))) :
    Nonempty (Parsed (expand g M) (.inl (g t).1) (.inl (g t).2)) := by
  let w : ↥D.left.edges := ⟨t,ht⟩
  let slot := some w
  have sides := D.children bi
  have sidesL : BiconnectedOn (markedClosure D.left.ends D.port₁ D.port₂) univ univ := by
    have eq : markedClosure D.left.ends D.port₁ D.port₂=D.leftEnds := by funext e; cases e <;> rfl
    exact eq ▸ sides.1
  have del := marked_edge_connected D.left.ends (u:=D.port₁) (v:=D.port₂)
    (fun eq => D.distinct (congrArg Subtype.val eq)) (D.left_whole bi) sidesL slot
  have del' : VertexConnected D.leftEnds (fun _ => True) (·≠slot) := by
    have eq : markedClosure D.left.ends D.port₁ D.port₂=D.leftEnds := by funext e; cases e <;> rfl
    simpa only [eq] using del
  have ed : IsEmpty (D.foldedB (B:=B) slot) := ⟨fun ⟨_,a⟩ => he.false a⟩
  have wt : IsEmpty (D.foldedW (W:=W) slot) := ⟨by
    rintro (z|⟨_,a⟩)
    · exact nomatch z
    · exact hw.false a⟩
  have children (i : Option ↥D.left.edges) (diff : i≠slot) :
      Nonempty (Parsed (D.folded M i) (.inl false) (.inl true)) := by
    cases i with
    | none =>
      apply fold_other D M right bi
      intro j hj
      exact child j (fun eq => (disjoint_left.mp D.disjoint ht) (eq ▸ hj))
    | some i => exact fold_real D M i (child i.val (fun eq => diff (congrArg some (Subtype.ext eq))))
  have openL := left slot del' _ _ (D.folded M) ed wt children
  exact ⟨openL.some.transport (D.foldedIso M) rfl rfl⟩

include bi left right in
theorem split_hole_rule : HoleRule g := by
  intro t _ B W _ _ M he hw child
  have mem : t∈D.left.edges ∪ D.right.edges := D.edgeCover ▸ mem_univ t
  rcases mem_union.mp mem with ht|ht
  · exact split_at_mark D bi left right M ht he hw child
  · exact split_at_mark D.flip bi right left M ht he hw child

end DistinctCycleLengths.NetworkBudget
end
