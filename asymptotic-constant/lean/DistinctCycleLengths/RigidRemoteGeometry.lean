module
public import DistinctCycleLengths.RigidSplitMarks

/-! When both selected fragments avoid their former common branch, they lie
on two distinct promoted links. The ends of the new ear are the two pins. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

namespace Pins
variable {I V : Type*} {d : I → ℕ} (P : Pins d) (g : I → V × V)

theorem remote_ends (r : P.Piece) (v : V) (old : v∈oldLabel g (P.origin r))
    (far : .inl v∉P.pair g r) :
    ∃ (p : P.Pos) (u : V), p.val=P.origin r ∧ oldLabel g p.val=s(v,u) ∧
      P.pair g r=s(.inl u,.inr p) := by
  rcases r with i|p
  · have ne : v≠(g i).1 := by
      intro eq;apply far;exact Sym2.mem_iff.mpr (Or.inl (congrArg Sum.inl eq))
    have side := (Sym2.mem_iff.mp old).resolve_left ne
    change v=(g i).2 at side
    have sel : i∈P.selected := by
      by_contra h
      apply far;simp [pair,splitGraph,endpoint,h,Sym2.mem_iff,side]
    refine ⟨⟨i,sel⟩,(g i).1,rfl,?_,?_⟩
    · rw [side];exact Sym2.eq_swap
    · simp [pair,splitGraph,endpoint,sel]
  · have ne : v≠(g p.val).2 := by
      intro eq;apply far;exact Sym2.mem_iff.mpr (Or.inr (congrArg Sum.inl eq))
    have side := (Sym2.mem_iff.mp old).resolve_right ne
    exact ⟨p,(g p.val).2,rfl,by rw [side];rfl,Sym2.eq_swap⟩

end Pins

namespace LinkModel.Ear
variable {F : Skeleton} {M : LinkModel F} (E : M.Ear)

theorem pin_endpoint (p : E.pins.Pos) : E.srcVertex=.inr p ∨ E.dstVertex=.inr p := by
  have locate (t : M.Node) (tip : E.atTip t) (eq : t=.inr ⟨p.val,E.pins.index p⟩) :
      E.location t tip=.inr p := by subst t;rfl
  rcases E.pin_tip p with h|h
  · exact Or.inl (locate _ _ h)
  · exact Or.inr (locate _ _ h)

theorem two_pins (p q : E.pins.Pos) (ne : p≠q) :
    E.extended.label none=s(.inr p,.inr q) ∧ ∀ z : E.pins.Pos,z=p ∨ z=q := by
  have dis : (Sum.inr p : M.verts ⊕ E.pins.Pos)≠.inr q := Sum.inr_injective.ne ne
  have ends : (E.srcVertex=.inr p ∧ E.dstVertex=.inr q) ∨
      (E.srcVertex=.inr q ∧ E.dstVertex=.inr p) := by
    rcases E.pin_endpoint p with l|l <;> rcases E.pin_endpoint q with r|r
    · exact False.elim (dis (l.symm.trans r))
    · exact Or.inl ⟨l,r⟩
    · exact Or.inr ⟨r,l⟩
    · exact False.elim (dis (l.symm.trans r))
  constructor
  · change s(E.srcVertex,E.dstVertex)=_
    rcases ends with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r];rfl
    · rw [l,r];exact Sym2.eq_swap
  · intro z
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rcases E.pin_endpoint z with h|h
    · exact Or.inl (Sum.inr.inj (h.symm.trans l))
    · exact Or.inr (Sum.inr.inj (h.symm.trans r))
    · exact Or.inr (Sum.inr.inj (h.symm.trans l))
    · exact Or.inl (Sum.inr.inj (h.symm.trans r))

end LinkModel.Ear
end DistinctCycleLengths.RigidApex
