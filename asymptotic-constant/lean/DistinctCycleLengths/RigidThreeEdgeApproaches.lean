module
public import DistinctCycleLengths.RigidThreeEdgeCross

/-! Approaches to the rails can be chosen while avoiding any two
specified vertices, provided both ends of the search survive. An
approach avoiding the ends of a crossing misses the entire crossing. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} {e f : Sym2 X} {x y : X}
variable (R : Rails G e f)

def Approach (R : Rails G e f) (x y : X) (D : Finset X) := ∃ P : Contact G (support R.top) (support R.bottom) x,
  y∉support P.stem ∧ ∀ z∈support P.stem,z∉D

theorem approaches [Fintype X] (conn : VertexConnectivity G 3) (ne : x≠y) (side : Sided R x y)
    (D : Finset X) (few : D.card<3) (start : (({x,y}:Set X) \ (D:Set X)).Nonempty)
    (finish : ((support R.top ∪ support R.bottom) \ (D:Set X)).Nonempty) :
    Approach R x y D ∨ Approach R.flipSide y x D := by
  obtain ⟨a,ha,b,hb,q,qp,safe,first⟩ := ear_avoiding G conn D few {x,y} _ start finish
  let p : G.Path a b := ⟨q,qp⟩
  have clear (z) (hz : z∈support p) (src : z=x ∨ z=y) : z=a := (first z hz).1 src
  have dest (z) (hz : z∈support p) (onC : z∈support R.top ∪ support R.bottom) := (first z hz).2 onC
  let mkTop (h : b∈support R.top) : Contact G (support R.top) (support R.bottom) a :=
    ⟨b,h,p,fun z hz h => dest z hz (Or.inl h),Set.disjoint_left.mpr (fun z hz b' =>
      Set.disjoint_left.mp R.disjoint h (dest z hz (Or.inr b') ▸ b'))⟩
  let mkBot (h : b∈support R.bottom) : Contact G (support R.bottom) (support R.top) a :=
    ⟨b,h,p,fun z hz h => dest z hz (Or.inr h),Set.disjoint_left.mpr (fun z hz a' =>
      Set.disjoint_left.mp R.disjoint (dest z hz (Or.inl a') ▸ a') h)⟩
  rcases ha with rfl|ha
  · have om : y∉support p := fun hit => ne (clear y hit (Or.inr rfl)).symm
    rcases hb with ht|hb
    · exact Or.inl ⟨mkTop ht,om,safe⟩
    · exact (om (side.2 b hb p (mkBot hb).away)).elim
  · change a=y at ha
    subst a
    have om : x∉support p := fun hit => ne (clear x hit (Or.inl rfl))
    rcases hb with ht|hb
    · exact (om (side.1 b ht p (mkTop ht).away)).elim
    · exact Or.inr ⟨mkBot hb,om,safe⟩

theorem crossing_disjoint (side : Sided R x y) (C : Cross R x y)
    (P : Contact G (support R.top) (support R.bottom) x)
    (om : y∉support P.stem) (nt : P.tip≠C.a) : Disjoint (support C.path) (support P.stem) := by
  apply Set.disjoint_left.mpr
  intro z hc hp
  have n : z≠P.tip := fun h => nt (C.first _ (h ▸ hc) P.hit)
  have na : z≠C.a := fun h => nt (P.single _ (h ▸ hp) C.top).symm
  have left := prefix_avoiding P.stem hp n.symm
  let rev : G.Path C.b C.a := ⟨_,C.path.property.reverse⟩
  have same : support rev=support C.path := by ext; simp [rev,support]
  have right := (prefix_avoiding rev (same.symm.subset hc) na.symm).symm
  apply Sided.no_bottom R side C.b C.bot
  apply Within.trans (left.mono (B:=(support R.top)ᶜ \ {y}) (fun v h =>
    ⟨fun t => h.2 (P.single v h.1 t),fun eq => om ((show v=y from eq) ▸ h.1)⟩))
  exact right.mono (fun v h => ⟨fun t => h.2 (C.first v (same.subset h.1) t),(C.safe v (same.subset h.1)).2⟩)

theorem no_avoiding_walk [Fintype X] (conn : VertexConnectivity G 3) (edge : G.Adj x y)
    (xo : x∉support R.top ∪ support R.bottom) (yo : y∉support R.top ∪ support R.bottom)
    (long : R.a≠R.c) (ef : e≠f) (bad : ¬TripleCycle G e f s(x,y))
    (w : G.Walk x y) (om : s(x,y)∉w.edges) (away : ∀ z∈w.support,z∉support R.top) : False :=
  touch_top R conn edge xo yo long ef bad w.toPath (fun h => om (w.edges_toPath_subset_edges h))
    (Set.disjoint_left.mpr (fun z hz => away z (w.support_toPath_subset_support hz)))

theorem approaches_disjoint [Fintype X] (conn : VertexConnectivity G 3) (edge : G.Adj x y)
    (xo : x∉support R.top ∪ support R.bottom) (yo : y∉support R.top ∪ support R.bottom)
    (long : R.a≠R.c) (ef : e≠f) (bad : ¬TripleCycle G e f s(x,y))
    (P : Contact G (support R.top) (support R.bottom) x) (Q : Contact G (support R.bottom) (support R.top) y)
    (pout : y∉support P.stem) (qout : x∉support Q.stem) : Disjoint (support P.stem) (support Q.stem) := by
  apply Set.disjoint_left.mpr
  intro z hp hq
  let p := P.stem.val.takeUntil z hp
  let q := Q.stem.val.takeUntil z hq
  have pn : P.tip≠z := fun h => Set.disjoint_left.mp Q.away hq (h ▸ P.hit)
  have pt : P.tip∉p.support := Walk.endpoint_notMem_support_takeUntil P.stem.property hp pn
  have pS (v) (h : v∈p.support) : v∈support P.stem := P.stem.val.support_takeUntil_subset_support hp h
  have qS (v) (h : v∈q.support) : v∈support Q.stem := Q.stem.val.support_takeUntil_subset_support hq h
  let w := p.append q.reverse
  apply no_avoiding_walk R conn edge xo yo long ef bad w
  · simp only [w,Walk.edges_append,List.mem_append,Walk.edges_reverse,List.mem_reverse,not_or]
    exact ⟨fun h => pout (pS _ (p.snd_mem_support_of_mem_edges h)),fun h => qout (qS _ (q.fst_mem_support_of_mem_edges h))⟩
  · intro v hv hit
    simp only [w,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hv
    rcases hv with h|h
    · exact pt (P.single v (pS _ h) hit ▸ h)
    · exact Set.disjoint_left.mp Q.away (qS _ h) hit

end DistinctCycleLengths.RigidApex.ThreeEdges
