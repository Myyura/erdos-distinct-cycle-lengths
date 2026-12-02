module
public import DistinctCycleLengths.RigidThreeEdgeSides

/-! Every alternative path between the ends of the off-cycle edge hits
both rails. Paths which miss the rails entirely have an interior vertex,
which can be joined to the cycle after deleting the two ends. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} {G : SimpleGraph X} {u v w : X} {e f : Sym2 X}
def Within (G : SimpleGraph X) (A : Set X) (u v : X) := ∃ p : G.Walk u v,∀ z∈p.support,z∈A
namespace Within
variable {A B : Set X}
theorem trans (p : Within G A u v) (q : Within G A v w) : Within G A u w := by
  obtain ⟨p,hp⟩ := p; obtain ⟨q,hq⟩ := q
  exact ⟨p.append q,fun z hz => ((Walk.mem_support_append_iff ..).mp hz).elim (hp z) (hq z)⟩
theorem symm (p : Within G A u v) : Within G A v u := by
  obtain ⟨p,hp⟩ := p; exact ⟨p.reverse,fun z hz => hp z (by simpa using hz)⟩
theorem mono (p : Within G A u v) (inc : A⊆B) : Within G B u v := by
  obtain ⟨p,hp⟩ := p; exact ⟨p,fun z hz => inc (hp z hz)⟩
end Within

theorem prefix_avoiding [DecidableEq X] (p : G.Path u v) (hit : w∈support p) (ne : v≠w) :
    Within G (support p \ {v}) u w := by
  refine ⟨p.val.takeUntil w hit,fun z hz => ⟨p.val.support_takeUntil_subset_support hit hz,?_⟩⟩
  intro eq
  exact Walk.endpoint_notMem_support_takeUntil p.property hit ne (eq ▸ hz)

theorem path_internal (p : G.Walk u v) (ne : u≠v) (off : s(u,v)∉p.edges) :
    ∃ z∈p.support,z≠u ∧ z≠v := by
  cases p with
  | nil => contradiction
  | @cons a c b h t =>
    refine ⟨c,List.mem_cons_of_mem _ t.start_mem_support,h.ne.symm,?_⟩
    rintro rfl
    exact off List.mem_cons_self

variable (R : Rails G e f) {x y : X}
theorem Sided.no_top (side : Sided R x y) (b : X) (bt : b∈support R.top) :
    ¬Within G ((support R.bottom)ᶜ \ {x}) y b := by
  rintro ⟨p,good⟩
  have ps (z) (hz : z∈support p.toPath) := good z (p.support_toPath_subset_support hz)
  have hit := side.1 b bt p.toPath (Set.disjoint_left.mpr (fun z h => (ps z h).1))
  exact (ps x hit).2 rfl

theorem Sided.no_bottom (side : Sided R x y) (b : X) (bt : b∈support R.bottom) :
    ¬Within G ((support R.top)ᶜ \ {y}) x b := by
  rintro ⟨p,good⟩
  have ps (z) (hz : z∈support p.toPath) := good z (p.support_toPath_subset_support hz)
  have hit := side.2 b bt p.toPath (Set.disjoint_left.mpr (fun z h => (ps z h).1))
  exact (ps y hit).2 rfl

variable [Fintype X] [DecidableEq X]
theorem Sided.touch_top (side : Sided R x y) (conn : VertexConnectivity G 3)
    (xo : x∉support R.top ∪ support R.bottom) (yo : y∉support R.top ∪ support R.bottom)
    (p : G.Path x y) (ne : x≠y) (off : s(x,y)∉p.val.edges) : ¬Disjoint (support p) (support R.top) := by
  classical
  intro dt
  have top := Set.disjoint_left.mp dt
  have bot (a) (ha : a∈support p) : a∉support R.bottom := by
    intro bad
    have diff : y≠a := fun eq => yo (Or.inr (eq.symm ▸ bad))
    exact Sided.no_bottom R side a bad ((prefix_avoiding p ha diff).mono (fun _ h => ⟨top h.1,h.2⟩))
  obtain ⟨v,hv,va,vb⟩ := path_internal p.val ne off
  let B := support R.top ∪ support R.bottom
  let D : Finset X := {x,y}
  have few : D.card<3 := by simp [D,ne]
  have bx : R.a∈B := .inl R.top.val.start_mem_support
  have br : R.a∉D := by
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨fun eq => xo (eq ▸ bx),fun eq => yo (eq ▸ bx)⟩
  obtain ⟨a,ha,b,hb,q,_,safe,first⟩ := ear_avoiding G conn D few (support p) B
    ⟨v,hv,by simp [D,va,vb]⟩ ⟨_,bx,br⟩
  have qa := safe a q.start_mem_support
  have ax : a≠x ∧ a≠y := by simpa [D] using qa
  rcases hb with hit|hit
  · let rev : G.Path y x := ⟨_,p.property.reverse⟩
    have eq : support rev=support p := by ext z; simp [support,rev]
    have pre := prefix_avoiding rev (eq.symm ▸ ha) ax.1.symm
    apply Sided.no_top R side b hit
    apply Within.trans (pre.mono (B:=(support R.bottom)ᶜ \ {x}) (fun z h => ⟨bot z (eq.subset h.1),h.2⟩))
    refine ⟨q,fun z hz => ⟨?_,?_⟩⟩
    · intro onB
      exact Set.disjoint_left.mp R.disjoint hit ((first z hz).2 (Or.inr onB) ▸ onB)
    · intro h; change z=x at h; exact safe z hz (by simp [D,h])
  · have pre := prefix_avoiding p ha ax.2.symm
    apply Sided.no_bottom R side b hit
    apply Within.trans (pre.mono (B:=(support R.top)ᶜ \ {y}) (fun _ h => ⟨top h.1,h.2⟩))
    refine ⟨q,fun z hz => ⟨?_,?_⟩⟩
    · intro onT
      exact Set.disjoint_left.mp R.disjoint ((first z hz).2 (Or.inl onT) ▸ onT) hit
    · intro h; change z=y at h; exact safe z hz (by simp [D,h])

theorem touch_top (conn : VertexConnectivity G 3) (edge : G.Adj x y)
    (xo : x∉support R.top ∪ support R.bottom) (yo : y∉support R.top ∪ support R.bottom)
    (long : R.a≠R.c) (ef : e≠f) (bad : ¬TripleCycle G e f s(x,y))
    (p : G.Path x y) (alt : s(x,y)∉p.val.edges) : ¬Disjoint (support p) (support R.top) := by
  rcases sides R conn edge xo yo long ef bad with a|b
  · exact Sided.touch_top R a conn xo yo p edge.ne alt
  · let rev : G.Path y x := ⟨_,p.property.reverse⟩
    have eq : support rev=support p := by ext z; simp [rev,support]
    simpa only [eq] using Sided.touch_top R b conn yo xo rev edge.ne.symm (by simpa [rev,Sym2.eq_swap] using alt)

end DistinctCycleLengths.RigidApex.ThreeEdges
