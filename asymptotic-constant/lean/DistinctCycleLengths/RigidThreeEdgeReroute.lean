module
public import DistinctCycleLengths.RigidThreeEdgeRails

/-! Replacing a segment of either rail by a path that meets the two
rails only at its ends. Both prescribed cross-edges then survive in a
cycle containing every edge of the replacement. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph
open scoped Classical
variable {X : Type*} {G : SimpleGraph X} {u v x y : X}

theorem meet_append {p : G.Walk u x} {q : G.Walk x v} (simple : (p.append q).IsPath)
    {z : X} (left : z∈p.support) (right : z∈q.support) : z=x := by
  by_contra h
  exact simple.ne_of_mem_support_of_append h left right rfl

structure Wings (p : G.Path u v) (x y : X) where
  before : G.Path u x
  after : G.Path y v
  before_in : support before ⊆ support p
  after_in : support after ⊆ support p
  separate : Disjoint (support before) (support after)

theorem exists_wings (p : G.Path u v) (hx : x∈support p) (hy : y∈support p) (ne : x≠y) :
    Nonempty (Wings p x y) ∨ Nonempty (Wings p y x) := by
  obtain ⟨l,r,hl,hr,hp⟩ := p.property.mem_support_iff_exists_append.mp hx
  have pu : (l.append r).IsPath := hp ▸ p.property
  have lin {z} (h : z∈l.support) : z∈support p := by
    change _∈p.val.support
    rw [hp,Walk.mem_support_append_iff]
    exact Or.inl h
  have rin {z} (h : z∈r.support) : z∈support p := by
    change _∈p.val.support
    rw [hp,Walk.mem_support_append_iff]
    exact Or.inr h
  change y∈p.val.support at hy
  rw [hp,Walk.mem_support_append_iff] at hy
  rcases hy with hy|hy
  · right
    obtain ⟨a,b,ha,_,eq⟩ := hl.mem_support_iff_exists_append.mp hy
    have ab : (a.append b).IsPath := eq ▸ hl
    have inc {z} (h : z∈a.support) : z∈l.support := by rw [eq,Walk.mem_support_append_iff]; exact Or.inl h
    refine ⟨⟨⟨a,ha⟩,⟨r,hr⟩,fun _ hz => lin (inc hz),fun _ hz => rin hz,Set.disjoint_left.mpr ?_⟩⟩
    intro z hz zz
    obtain rfl := meet_append pu (inc hz) zz
    exact ne (meet_append ab hz b.end_mem_support)
  · left
    obtain ⟨a,b,_,hb,eq⟩ := hr.mem_support_iff_exists_append.mp hy
    have ab : (a.append b).IsPath := eq ▸ hr
    have inc {z} (h : z∈b.support) : z∈r.support := by rw [eq,Walk.mem_support_append_iff]; exact Or.inr h
    refine ⟨⟨⟨l,hl⟩,⟨b,hb⟩,fun _ hz => lin hz,fun _ hz => rin (inc hz),Set.disjoint_left.mpr ?_⟩⟩
    intro z hz zz
    obtain rfl := meet_append pu hz (inc zz)
    exact ne (meet_append ab a.start_mem_support zz)

def TripleCycle (G : SimpleGraph X) (e f g : Sym2 X) : Prop :=
  ∃ v,∃ w : G.Walk v v,w.IsCycle ∧ e∈w.edges ∧ f∈w.edges ∧ g∈w.edges

variable {e f g : Sym2 X} (R : Rails G e f)

theorem reroute_wings (w : Wings R.top x y) (p : G.Path x y)
    (ear : ∀ z,z∈support p → z∈support R.top → z=x ∨ z=y)
    (off : Disjoint (support p) (support R.bottom)) (ef : e≠f) (mark : g∈p.val.edges) :
    TripleCycle G e f g := by
  let t := w.before.val.append p.val
  have dis := Set.disjoint_left.mp w.separate
  have tx : x∈support w.before := w.before.val.end_mem_support
  have ty : y∈support w.after := w.after.val.start_mem_support
  have st : t.IsPath := join_at _ _ w.before.property p.property (by
    intro z hz hp
    exact (ear z hp (w.before_in hz)).resolve_right (fun q => dis hz (q ▸ ty)))
  let z := t.append w.after.val
  have sz : z.IsPath := join_at _ _ st w.after.property (by
    intro a ha hw
    rw [Walk.mem_support_append_iff] at ha
    rcases ha with l|r
    · exact (dis l hw).elim
    · exact (ear a r (w.after_in hw)).resolve_left (fun q => dis (q ▸ tx) hw))
  have db : Disjoint (support (⟨z,sz⟩ : G.Path R.a R.c)) (support R.bottom) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    change a∈(t.append w.after.val).support at ha
    simp only [t,Walk.mem_support_append_iff] at ha
    rcases ha with (l|p)|r
    · exact Set.disjoint_left.mp R.disjoint (w.before_in l) hb
    · exact Set.disjoint_left.mp off p hb
    · exact Set.disjoint_left.mp R.disjoint (w.after_in r) hb
  let S : Rails G e f := { R with top := ⟨z,sz⟩, disjoint := db }
  exact ⟨_,S.around,S.around_cycle ef,S.marks.1,S.marks.2,S.top_mem (by simp [S,z,t,Walk.edges_append,mark])⟩

theorem reroute_top (hx : x∈support R.top) (hy : y∈support R.top) (ne : x≠y) (p : G.Path x y)
    (ear : ∀ z,z∈support p → z∈support R.top → z=x ∨ z=y)
    (off : Disjoint (support p) (support R.bottom)) (ef : e≠f) (mark : g∈p.val.edges) :
    TripleCycle G e f g := by
  rcases exists_wings R.top hx hy ne with a|b
  · obtain ⟨w⟩ := a
    exact reroute_wings R w p ear off ef mark
  · obtain ⟨w⟩ := b
    let rev : G.Path y x := ⟨_,p.property.reverse⟩
    have eq : support rev=support p := by ext z; simp [rev,support]
    exact reroute_wings R w rev (fun z hz h => (ear z (eq ▸ hz) h).symm) (by rwa [eq]) ef (by simpa [rev] using mark)

end DistinctCycleLengths.RigidApex.ThreeEdges
