module
public import DistinctCycleLengths.RigidThreeEdgeApproaches

/-! Reversing the rails and interchanging the two sides preserve the
paths and all edge exclusions used in the three-edge argument. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph
open scoped Classical
variable {X : Type*} {G : SimpleGraph X} {e f g : Sym2 X} {x y : X}

theorem TripleCycle.swapLeft (h : TripleCycle G e f g) : TripleCycle G f e g := by
  obtain ⟨_,_,a,b,c,d⟩ := h; exact ⟨_,_,a,c,b,d⟩
theorem TripleCycle.swapRight (h : TripleCycle G e f g) : TripleCycle G e g f := by
  obtain ⟨_,_,a,b,c,d⟩ := h; exact ⟨_,_,a,b,d,c⟩

def Contact.change {A B A' B' : Set X} (P : Contact G A B x) (left : A'=A) (right : B'=B) : Contact G A' B' x :=
  ⟨P.tip,left.symm ▸ P.hit,P.stem,fun z h hz => P.single z h (left.subset hz),right.symm ▸ P.away⟩

namespace Rails
variable (R : Rails G e f)
@[simp] theorem top_end_support : support R.flipEnd.top=support R.top := by ext; simp [support,flipEnd]
@[simp] theorem bot_end_support : support R.flipEnd.bottom=support R.bottom := by ext; simp [support,flipEnd]
end Rails

variable (R : Rails G e f)
def Cross.flipEnd (c : Cross R x y) : Cross R.flipEnd x y :=
  ⟨c.a,c.b,by simpa using c.top,by simpa using c.bot,c.path,c.safe,
    by simpa using c.first,by simpa using c.last,c.right_unused,c.left_unused⟩

def Cross.flipSide (c : Cross R x y) : Cross R.flipSide y x where
  a := c.b
  b := c.a
  top := c.bot
  bot := c.top
  path := ⟨_,c.path.property.reverse⟩
  safe z h := (c.safe z (by simpa [support,Walk.support_reverse] using h)).symm
  first z h hz := c.last z (by simpa [support,Walk.support_reverse] using h) hz
  last z h hz := c.first z (by simpa [support,Walk.support_reverse] using h) hz
  left_unused := by simpa using c.left_unused
  right_unused := by simpa using c.right_unused

def flipWings {a b : X} (W : Wings R.top a b) : Wings R.flipEnd.top b a := by
  let q : G.Path R.c b := ⟨W.after.val.reverse,W.after.property.reverse⟩
  let p : G.Path a R.a := ⟨W.before.val.reverse,W.before.property.reverse⟩
  have qs : support q=support W.after := by ext z; simp [q,support]
  have ps : support p=support W.before := by ext z; simp [p,support]
  exact ⟨q,p,fun _ hz => R.top_end_support.symm.subset (W.after_in (qs.subset hz)),
    fun _ hz => R.top_end_support.symm.subset (W.before_in (ps.subset hz)),
    W.separate.symm.mono qs.subset ps.subset⟩

theorem Sided.flipEnd (s : Sided R x y) : Sided R.flipEnd x y := by simpa only [Sided,Rails.top_end_support,Rails.bot_end_support] using s
theorem Sided.flipSide (s : Sided R x y) : Sided R.flipSide y x := ⟨s.2,s.1⟩

end DistinctCycleLengths.RigidApex.ThreeEdges
