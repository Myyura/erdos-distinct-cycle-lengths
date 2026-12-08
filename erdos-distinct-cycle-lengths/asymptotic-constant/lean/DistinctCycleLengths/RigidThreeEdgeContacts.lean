module
public import DistinctCycleLengths.RigidThreeEdgeTouch

/-! Moving the second cross-edge along two disjoint approaches. The
prefixes of the old rails and the approaches are explicit, so the
vertices omitted by the new rails can be tracked. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph
open scoped Classical
variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} {a b c d x y : X}
structure Contact (G : SimpleGraph X) (A B : Set X) (x : X) where
  tip : X
  hit : tip∈A
  stem : G.Path x tip
  single : ∀ z∈support stem,z∈A → z=tip
  away : Disjoint (support stem) B

namespace Contact
variable {A B : Set X} (C : Contact G A B x)
def trivial (h : x∈A) (out : x∉B) : Contact G A B x :=
  ⟨x,h,⟨.nil,Walk.IsPath.nil⟩,by simp [support],by simpa [support] using out⟩

variable (p : G.Path a c) (h : A=support p)
def initial : G.Walk a C.tip := p.val.takeUntil _ (h ▸ C.hit)

theorem initial_subset : ∀ z∈(C.initial p h).support,z∈A :=
  fun _ hz => h.symm ▸ p.val.support_takeUntil_subset_support _ hz

theorem initial_misses_end (ne : c≠C.tip) : c∉(C.initial p h).support :=
  Walk.endpoint_notMem_support_takeUntil p.property _ ne

def rail : G.Path a x := by
  let q := C.initial p h
  let s := C.stem.val.reverse
  have hq : q.IsPath := p.property.takeUntil _
  refine ⟨q.append s,join_at q s hq C.stem.property.reverse ?_⟩
  exact fun z hz hs => C.single z (by simpa [s,support] using hs) (C.initial_subset p h z hz)

theorem rail_support (z : X) : z∈support (C.rail p h) ↔ z∈(C.initial p h).support ∨ z∈support C.stem := by
  simp [rail,support,Walk.mem_support_append_iff]

theorem rail_misses_end (ne : c≠C.tip) : c∉support (C.rail p h) := by
  intro hit
  rcases (C.rail_support p h _).mp hit with a|b
  · exact C.initial_misses_end p h ne a
  · exact ne (C.single c b (h.symm ▸ p.val.end_mem_support))

end Contact

variable {e f : Sym2 X} (R : Rails G e f)
def shift (P : Contact G (support R.top) (support R.bottom) x)
    (Q : Contact G (support R.bottom) (support R.top) y) (edge : G.Adj x y)
    (sep : Disjoint (support P.stem) (support Q.stem)) : Rails G e s(x,y) where
  a := R.a
  b := R.b
  c := x
  d := y
  top := P.rail R.top rfl
  bottom := Q.rail R.bottom rfl
  left := R.left
  right := edge
  leftEdge := R.leftEdge
  rightEdge := rfl
  disjoint := by
    apply Set.disjoint_left.mpr
    intro z ht hb
    rcases (P.rail_support R.top rfl z).mp ht with pt|ps <;> rcases (Q.rail_support R.bottom rfl z).mp hb with qb|qs
    · exact Set.disjoint_left.mp R.disjoint (P.initial_subset R.top rfl z pt) (Q.initial_subset R.bottom rfl z qb)
    · exact Set.disjoint_left.mp Q.away qs (P.initial_subset R.top rfl z pt)
    · exact Set.disjoint_left.mp P.away ps (Q.initial_subset R.bottom rfl z qb)
    · exact Set.disjoint_left.mp sep ps qs

theorem shift_omits (P : Contact G (support R.top) (support R.bottom) x)
    (Q : Contact G (support R.bottom) (support R.top) y) (edge : G.Adj x y)
    (sep : Disjoint (support P.stem) (support Q.stem)) (nc : R.c≠P.tip) (nd : R.d≠Q.tip) :
    let S := shift R P Q edge sep
    R.c∉support S.top∪support S.bottom ∧ R.d∉support S.top∪support S.bottom := by
  have ctop : R.c∈support R.top := R.top.val.end_mem_support
  have dbot : R.d∈support R.bottom := R.bottom.val.end_mem_support
  constructor
  · rintro (h|h)
    · exact P.rail_misses_end _ rfl nc h
    · rcases (Q.rail_support R.bottom rfl _).mp h with l|r
      · exact Set.disjoint_left.mp R.disjoint ctop (Q.initial_subset _ rfl _ l)
      · exact Set.disjoint_left.mp Q.away r ctop
  · rintro (h|h)
    · rcases (P.rail_support R.top rfl _).mp h with l|r
      · exact Set.disjoint_left.mp R.disjoint (P.initial_subset _ rfl _ l) dbot
      · exact Set.disjoint_left.mp P.away r dbot
    · exact Q.rail_misses_end _ rfl nd h

end DistinctCycleLengths.RigidApex.ThreeEdges
