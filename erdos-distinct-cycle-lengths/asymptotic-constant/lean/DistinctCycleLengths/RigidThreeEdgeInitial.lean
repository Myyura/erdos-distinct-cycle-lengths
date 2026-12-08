module
public import DistinctCycleLengths.RigidThreeEdgeClear
public import DistinctCycleLengths.RigidThreeEdgeStart

/-! The initial off-rail reduction. If an end of the third edge lies
on a rail, a path from its other end after deletion of that vertex
either replaces a rail segment or shifts the pair of marked edges. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X} {e f g : Sym2 X} {x y : X}
def Full (G : SimpleGraph X) (e f g : Sym2 X) := (G.deleteEdges {e,f,g}).Connected
omit [Fintype X] [DecidableEq X] in
theorem Full.swapLeft (h : Full G e f g) : Full G f e g := by
  have eq : ({f,e,g}:Set (Sym2 X))={e,f,g} := by ext; simp; tauto
  simpa only [Full,eq] using h
omit [Fintype X] [DecidableEq X] in
theorem Full.swapRight (h : Full G e f g) : Full G e g f := by
  have eq : ({e,g,f}:Set (Sym2 X))={e,f,g} := by ext; simp; tauto
  simpa only [Full,eq] using h

variable (R : Rails G e f) (conn : VertexConnectivity G 3) (edge : G.Adj x y)
    (I : Independent e f s(x,y)) (full : Full G e f s(x,y))

include conn edge I full in
theorem solve_clear (xo : x∉support R.top∪support R.bottom) (yo : y∉support R.top∪support R.bottom) :
    TripleCycle G e f s(x,y) := by
  exact clear_three_cycle R conn edge xo yo
    (fun h => I.ef _ (first_mem R) (h.symm ▸ third_mem R))
    (fun h => I.ef _ (second_mem R) (h.symm ▸ fourth_mem R))
    (fun h => I.ef _ (first_mem R) (h ▸ first_mem R))
    (fun h => I.eg _ (first_mem R) (h ▸ first_mem R))
    (fun h => I.fg _ (third_mem R) (h ▸ third_mem R)) full

include conn edge I full in
private theorem shift_initial (onT : x∈support R.top)
    (Q : Contact G (support R.bottom) (support R.top) y) (nd : R.d≠Q.tip) : TripleCycle G e f s(x,y) := by
  let P : Contact G (support R.top) (support R.bottom) x := Contact.trivial onT (Set.disjoint_left.mp R.disjoint onT)
  have ds : Disjoint (support P.stem) (support Q.stem) := by
    apply Set.disjoint_left.mpr
    intro z hz hq
    obtain rfl : z=x := by simpa [P,Contact.trivial,support] using hz
    exact Set.disjoint_left.mp Q.away hq onT
  have nc : R.c≠x := fun h => I.fg _ (third_mem R) (h.symm ▸ Sym2.mem_mk_left x y)
  let S := shift R P Q edge ds
  obtain ⟨ct,dt⟩ := shift_omits R P Q edge ds nc nd
  have int : Independent e s(x,y) s(R.c,R.d) := R.rightEdge.symm ▸ I.swapRight
  have yes : Full G e s(x,y) s(R.c,R.d) := R.rightEdge.symm ▸ full.swapRight
  have tr := solve_clear S conn R.right int yes ct dt
  exact (R.rightEdge ▸ tr).swapRight

include conn edge I full in
private theorem one_end (onT : x∈support R.top) (yo : y∉support R.top∪support R.bottom) : TripleCycle G e f s(x,y) := by
  let B := support R.top ∪ support R.bottom
  have bot : R.b∈support R.bottom := R.bottom.val.start_mem_support
  have bx : R.b≠x := fun eq => Set.disjoint_left.mp R.disjoint onT (eq ▸ bot)
  obtain ⟨z,hs,b,hb,p,hp,safe,first⟩ := ear_avoiding G conn {x} (by simp) {y} B
    ⟨y,by simp,by simp [edge.ne.symm]⟩ ⟨R.b,Or.inr bot,by simp [bx]⟩
  have zy : z=y := hs
  subst z
  let q : G.Path y b := ⟨p,hp⟩
  have noX : x∉support q := fun h => safe x h (by simp)
  have diff : x≠b := fun h => noX (h.symm ▸ p.end_mem_support)
  have firstB (z) (hz : z∈support q) (hb : z∈B) := (first z hz).2 hb
  rcases hb with top|bottom
  · let w : G.Path x b := ⟨.cons edge p,(Walk.cons_isPath_iff ..).mpr ⟨hp,noX⟩⟩
    have ef : e≠f := fun h => I.ef _ (first_mem R) (h ▸ first_mem R)
    apply reroute_top R onT top diff w _ _ ef (by simp [w])
    · intro z hz h
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inl rfl
      · exact Or.inr (firstB z hz (Or.inl h))
    · apply Set.disjoint_left.mpr
      intro z hz bot
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Set.disjoint_left.mp R.disjoint onT bot
      · exact Set.disjoint_left.mp R.disjoint top (firstB z hz (Or.inr bot) ▸ bot)
  · let Q : Contact G (support R.bottom) (support R.top) y :=
      ⟨b,bottom,q,fun z hz h => firstB z hz (.inr h),Set.disjoint_left.mpr (fun z hz h =>
        Set.disjoint_left.mp R.disjoint (firstB z hz (.inl h) ▸ h) bottom)⟩
    by_cases nd : R.d≠Q.tip
    · exact shift_initial R conn edge I full onT Q nd
    · have bd : R.b≠R.d := fun h => I.ef _ (second_mem R) (h.symm ▸ fourth_mem R)
      have bs : R.b≠Q.tip := by exact (not_not.mp nd) ▸ bd
      exact (shift_initial R.flipEnd conn edge I.swapLeft full.swapLeft (by simpa using onT)
        (Q.change R.bot_end_support R.top_end_support) bs).swapLeft

include conn edge I full in
theorem solve_off_vertex (yo : y∉support R.top ∪ support R.bottom) : TripleCycle G e f s(x,y) := by
  by_cases onC : x∈support R.top∪support R.bottom
  · rcases onC with a|b
    · exact one_end R conn edge I full a yo
    · exact one_end R.flipSide conn edge I full b (by simpa [Rails.flipSide,Set.union_comm] using yo)
  · exact solve_clear R conn edge I full onC yo

end DistinctCycleLengths.RigidApex.ThreeEdges
