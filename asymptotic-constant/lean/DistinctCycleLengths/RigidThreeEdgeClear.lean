module
public import DistinctCycleLengths.RigidThreeEdgeExchange
public import DistinctCycleLengths.RigidThreeEdgeSymmetry

/-! A cycle through all the marks once one of the marked edges has
both ends off the rails for the other two. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X} {e f : Sym2 X} {x y : X}
variable (R : Rails G e f) (conn : VertexConnectivity G 3) (edge : G.Adj x y)
    (xo : x∉support R.top∪support R.bottom) (yo : y∉support R.top∪support R.bottom)
    (lt : R.a≠R.c) (lb : R.b≠R.d) (ef : e≠f) (eg : e≠s(x,y)) (fg : f≠s(x,y))
    (bad : ¬TripleCycle G e f s(x,y)) (side : Sided R x y) (C : Cross R x y)

include conn xo yo edge lt ef eg bad side C in
private theorem from_wings (P : Contact G (support R.top) (support R.bottom) x)
    (om : y∉support P.stem) (tip : P.tip≠C.a) (W : Wings R.top P.tip C.a) : False := by
  let D : Finset X := {x,R.d}
  have yt : y≠R.d := fun h => yo (.inr (h.symm ▸ R.bottom.val.end_mem_support))
  have st : (({x,y}:Set X) \ (D:Set X)).Nonempty := ⟨y,by simp,by simp [D,edge.ne.symm,yt]⟩
  have ar : R.a∈support R.top := R.top.val.start_mem_support
  have ax : R.a≠x := fun h => xo (.inl (h ▸ ar))
  have ad : R.a≠R.d := fun h => Set.disjoint_left.mp R.disjoint ar (h.symm ▸ R.bottom.val.end_mem_support)
  have fin : ((support R.top ∪ support R.bottom) \ (D:Set X)).Nonempty := ⟨R.a,.inl ar,by simp [D,ax,ad]⟩
  have two : D.card<3 := by have := card_insert_le x ({R.d}:Finset X); simp [D] at *; omega
  rcases approaches R conn edge.ne side D two st fin with ⟨p,_,safe⟩|⟨q,oq,safe⟩
  · exact safe x p.stem.val.start_mem_support (by simp [D])
  · have nd : R.d≠q.tip := fun h => safe _ q.stem.val.end_mem_support (by simp [D,h])
    exact exchange R conn edge xo eg bad C P q (approaches_disjoint R conn edge xo yo lt ef bad P q om oq)
      (crossing_disjoint R side C P om tip) nd W

include conn xo yo edge lt ef eg fg bad side C in
private theorem from_lead (P : Contact G (support R.top) (support R.bottom) x)
    (om : y∉support P.stem) (tip : P.tip≠C.a) : False := by
  rcases exists_wings R.top P.hit C.top tip with left|right
  · exact from_wings R conn edge xo yo lt ef eg bad side C P om tip left.some
  · let p := P.change R.top_end_support R.bot_end_support
    exact from_wings R.flipEnd conn edge (by simpa using xo) (by simpa using yo) lt.symm ef.symm fg
      (fun h => bad h.swapLeft) (Sided.flipEnd R side) (Cross.flipEnd R C) p om tip (flipWings R right.some)

include conn xo yo edge lt lb ef eg fg bad side C in
private theorem from_sides : False := by
  let D : Finset X := {C.a,C.b}
  have ax : x≠C.a := fun h => xo (.inl (h.symm ▸ C.top))
  have bx : x≠C.b := fun h => xo (.inr (h.symm ▸ C.bot))
  have st : (({x,y}:Set X) \ (D:Set X)).Nonempty := ⟨x,by simp,by simp [D,ax,bx]⟩
  have fin : ((support R.top ∪ support R.bottom) \ (D:Set X)).Nonempty := by
    have outside (z) (onT : z∈support R.top) (diff : z≠C.a) : z∉D := by
      have h : z≠C.b := fun eq => Set.disjoint_left.mp R.disjoint onT (eq.symm ▸ C.bot)
      simp [D,diff,h]
    by_cases eq : R.a=C.a
    · exact ⟨R.c,.inl R.top.val.end_mem_support,outside _ R.top.val.end_mem_support (eq ▸ lt.symm)⟩
    · exact ⟨R.a,.inl R.top.val.start_mem_support,outside _ R.top.val.start_mem_support eq⟩
  have two : D.card<3 := by have := card_insert_le C.a ({C.b}:Finset X); simp [D] at *; omega
  rcases approaches R conn edge.ne side D two st fin with ⟨p,om,safe⟩|⟨q,om,safe⟩
  · exact from_lead R conn edge xo yo lt ef eg fg bad side C p om
      (fun h => safe _ p.stem.val.end_mem_support (by simp [D,h]))
  · have eq : s(y,x)=s(x,y) := Sym2.eq_swap
    exact from_lead R.flipSide conn edge.symm (by simpa [Rails.flipSide,Set.union_comm] using yo)
      (by simpa [Rails.flipSide,Set.union_comm] using xo) lb ef (by rwa [eq]) (by rwa [eq])
      (by rwa [eq]) (Sided.flipSide R side) (Cross.flipSide R C) q om
      (fun h => safe _ q.stem.val.end_mem_support (by simp [D,Cross.flipSide,h]))

include conn xo yo edge lt lb ef eg fg in
theorem clear_three_cycle (full : (G.deleteEdges {e,f,s(x,y)}).Connected) : TripleCycle G e f s(x,y) := by
  by_contra missing
  obtain ⟨W⟩ := cross_exists R conn edge xo yo lt lb ef missing full
  rcases sides R conn edge xo yo lt ef missing with s|s
  · exact from_sides R conn edge xo yo lt lb ef eg fg missing s W
  · have eq : s(y,x)=s(x,y) := Sym2.eq_swap
    let Z : Cross R y x := { W with safe := fun z hz => (W.safe z hz).symm }
    exact from_sides R conn edge.symm yo xo lt lb ef (by rwa [eq]) (by rwa [eq]) (by rwa [eq]) s Z

end DistinctCycleLengths.RigidApex.ThreeEdges
