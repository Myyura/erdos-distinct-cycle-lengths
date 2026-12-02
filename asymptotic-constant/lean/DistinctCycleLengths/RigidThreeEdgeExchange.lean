module
public import DistinctCycleLengths.RigidThreeEdgeApproaches

/-! The last exchange in Lovász's argument. Two approaches and the
left cross-edge give new rails. The right cross-edge has an alternative
walk along the far top segment, the crossing and the original bottom
rail, entirely outside the new top rail. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} {e f : Sym2 X} {x y : X}
variable (R : Rails G e f)
theorem exchange [Fintype X] (conn : VertexConnectivity G 3) (xy : G.Adj x y)
    (xo : x∉support R.top∪support R.bottom) (eg : e≠s(x,y))
    (bad : ¬TripleCycle G e f s(x,y)) (C : Cross R x y)
    (P : Contact G (support R.top) (support R.bottom) x)
    (Q : Contact G (support R.bottom) (support R.top) y)
    (sep : Disjoint (support P.stem) (support Q.stem)) (clean : Disjoint (support C.path) (support P.stem))
    (nd : R.d≠Q.tip) (W : Wings R.top P.tip C.a) : False := by
  let A : Contact G (support W.before) (support R.bottom) x :=
    ⟨P.tip,W.before.val.end_mem_support,P.stem,fun z h t => P.single z h (W.before_in t),P.away⟩
  let t := A.rail W.before rfl
  let b := Q.rail R.bottom rfl
  have ti (z) (hz : z∈support t) : z∈support W.before ∨ z∈support P.stem :=
    ((A.rail_support W.before rfl z).mp hz).imp_left (A.initial_subset _ rfl z)
  have bi (z) (hz : z∈support b) : z∈support R.bottom ∨ z∈support Q.stem :=
    ((Q.rail_support R.bottom rfl z).mp hz).imp_left (Q.initial_subset _ rfl z)
  have dis : Disjoint (support t) (support b) := by
    apply Set.disjoint_left.mpr
    intro z hz hq
    rcases ti z hz with l|r <;> rcases bi z hq with a|b
    · exact Set.disjoint_left.mp R.disjoint (W.before_in l) a
    · exact Set.disjoint_left.mp Q.away b (W.before_in l)
    · exact Set.disjoint_left.mp P.away r a
    · exact Set.disjoint_left.mp sep r b
  let S : Rails G e s(x,y) := ⟨_,_,_,_,t,b,dis,R.left,xy,R.leftEdge,rfl⟩
  have ac : R.c∈support W.after := W.after.val.end_mem_support
  have zz : C.a∈support W.after := W.after.val.start_mem_support
  have pp : P.tip∈support W.before := W.before.val.end_mem_support
  have sa (z) (hz : z∈support W.after) : z∉support t := by
    intro h
    rcases ti _ h with l|r
    · exact Set.disjoint_left.mp W.separate l hz
    · exact Set.disjoint_left.mp W.separate pp (P.single _ r (W.after_in hz) ▸ hz)
  have sb (z) (hz : z∈support R.bottom) : z∉support t := by
    intro h
    rcases ti _ h with l|r
    · exact Set.disjoint_left.mp R.disjoint (W.before_in l) hz
    · exact Set.disjoint_left.mp P.away r hz
  have sc (z) (hz : z∈support C.path) : z∉support t := by
    intro h
    rcases ti _ h with l|r
    · exact Set.disjoint_left.mp W.separate (C.first _ hz (W.before_in l) ▸ l) zz
    · exact Set.disjoint_left.mp clean hz r
  have ct : R.c∈support R.top := W.after_in ac
  have db : R.d∈support R.bottom := R.bottom.val.end_mem_support
  have co : R.c∉support S.top ∪ support S.bottom := by
    rintro (l|r)
    · exact sa _ ac l
    · rcases bi _ r with k|k
      · exact Set.disjoint_left.mp R.disjoint ct k
      · exact Set.disjoint_left.mp Q.away k ct
  have doff : R.d∉support S.top ∪ support S.bottom := by
    rintro (l|r)
    · exact sb _ db l
    · exact Q.rail_misses_end R.bottom rfl nd r
  have long : S.a≠S.c := fun h => xo (Or.inl ((show R.a=x from h) ▸ R.top.val.start_mem_support))
  have bad' : ¬TripleCycle G e s(x,y) s(R.c,R.d) := by
    rintro ⟨z,p,hp,he,hxy,hcd⟩
    exact bad ⟨z,p,hp,he,R.rightEdge ▸ hcd,hxy⟩
  let r := R.bottom.val.dropUntil C.b C.bot
  have rs (z) (hz : z∈r.support) : z∈support R.bottom := R.bottom.val.support_dropUntil_subset_support _ hz
  let p := W.after.val.reverse.append (C.path.val.append r)
  apply no_avoiding_walk S conn R.right co doff long eg bad' p
  · simp only [p,Walk.edges_append,List.mem_append,Walk.edges_reverse,List.mem_reverse,not_or]
    refine ⟨fun h => Set.disjoint_left.mp R.disjoint (W.after_in (W.after.val.snd_mem_support_of_mem_edges h)) db,?_,
      fun h => Set.disjoint_left.mp R.disjoint ct (rs _ (r.fst_mem_support_of_mem_edges h))⟩
    simpa [R.rightEdge] using C.right_unused
  · intro z hz
    simp only [p,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hz
    rcases hz with a|a|a
    · exact sa _ a
    · exact sc _ a
    · exact sb _ (rs _ a)

end DistinctCycleLengths.RigidApex.ThreeEdges
