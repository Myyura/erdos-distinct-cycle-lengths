module
public import DistinctCycleLengths.V2C8SparseReduction

/-! The two initial separator statements for a marked kernel deletion.
Two-vertex separators put the two marks on opposite sides; a cut of
at most two edges cannot have two vertices on both shores. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex ThreeCut
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def agreesOutside (S : Finset V) (c : V → Bool) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S,G.Adj x y → c x=c y

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem constant_if_marks_agree (conn : VertexConnectivity G 3) (e : G.edgeSet) (S : Finset V)
    (small : S.card<3) (c : V → Bool) (onRest : agreesOutside (eraseEdge G e) S c)
    (restore : e.val.out.1∉S → e.val.out.2∉S → c e.val.out.1=c e.val.out.2) :
    ∀ x ∉ S,∀ y ∉ S,c x=c y := by
  apply conn.2 S small c
  intro x hx y hy xy
  by_cases deleted : s(x,y)=e.val
  · rcases Sym2.eq_iff.mp (deleted.trans e.val.out_eq.symm) with ⟨a,b⟩|⟨a,b⟩
    · subst x;subst y;exact restore hx hy
    · subst x;subst y;exact (restore hy hx).symm
  · exact onRest x hx y hy ((edge_survives G e _).mpr ⟨xy,deleted⟩)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem cut_separates_marks (conn : VertexConnectivity G 3) (e : G.edgeSet) (S : Finset V)
    (small : S.card<3) (c : V → Bool) (onRest : agreesOutside (eraseEdge G e) S c)
    (separates : ∃ x∉S,∃ y∉S,c x≠c y) :
    e.val.out.1∉S ∧ e.val.out.2∉S ∧ c e.val.out.1≠c e.val.out.2 := by
  obtain ⟨x,hx,y,hy,diff⟩ := separates
  have bad := fun h => diff (constant_if_marks_agree G conn e S small c onRest h x hx y hy)
  exact ⟨fun h => bad fun survive _ => (survive h).elim,
    fun h => bad fun _ survive => (survive h).elim,fun h => bad fun _ _ => h⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem components_meet_marks (conn : VertexConnectivity G 3) (e : G.edgeSet) (S : Finset V)
    (small : S.card<3) (u : e.val.out.1∉S) (v : e.val.out.2∉S) (w : {x : V // x∉S}) :
    let H := (eraseEdge G e).induce {x | x∉S}
    H.Reachable w ⟨e.val.out.1,u⟩ ∨ H.Reachable w ⟨e.val.out.2,v⟩ := by
  let H := (eraseEdge G e).induce {x | x∉S}
  let c (x : V) : Bool := if h : x∉S then decide (H.Reachable w ⟨x,h⟩) else false
  have good (x : V) (hx : x∉S) : c x=true ↔ H.Reachable w ⟨x,hx⟩ := by simp [c,hx]
  have agree : agreesOutside (eraseEdge G e) S c := by
    intro x hx y hy xy
    have edge : H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := xy
    apply Bool.eq_iff_iff.mpr
    rw [good x hx,good y hy]
    exact ⟨fun path => path.trans edge.reachable,fun path => path.trans edge.symm.reachable⟩
  change H.Reachable w ⟨e.val.out.1,u⟩ ∨ H.Reachable w ⟨e.val.out.2,v⟩
  by_contra missing
  have off₁ : c e.val.out.1=false := Bool.eq_false_iff.mpr (fun h => missing (Or.inl ((good _ u).mp h)))
  have off₂ : c e.val.out.2=false := Bool.eq_false_iff.mpr (fun h => missing (Or.inr ((good _ v).mp h)))
  have same := constant_if_marks_agree G conn e S small c agree (fun _ _ => off₁.trans off₂.symm)
  have which := same w w.property _ u
  rw [off₁] at which
  exact Bool.noConfusion (which.symm.trans ((good _ w.property).mpr (Reachable.refl _)))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem survives_at_unmarked (e : G.edgeSet) {a z : V} (az : G.Adj a z)
    (left : z≠e.val.out.1) (right : z≠e.val.out.2) : (eraseEdge G e).Adj a z := by
  change s(a,z)∈(eraseEdge G e).edgeSet
  apply (edge_survives G e s(a,z)).mpr
  refine ⟨az,fun he => ?_⟩
  rcases Sym2.eq_iff.mp (he.trans e.val.out_eq.symm) with ⟨_,b⟩|⟨_,b⟩
  · exact right b
  · exact left b

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The third vertex of an actual triangle lies in every genuine
two-vertex separator of the marked deletion. -/
theorem triangle_separator_owns_vertex (conn : VertexConnectivity G 3) (e : G.edgeSet)
    (S : Finset V) (small : S.card<3) (c : V → Bool) (onRest : agreesOutside (eraseEdge G e) S c)
    (splits : ∃ x∉S,∃ y∉S,c x≠c y) (z : V)
    (uz : G.Adj e.val.out.1 z) (vz : G.Adj e.val.out.2 z) : z∈S := by
  by_contra disjoint
  obtain ⟨u,v,diff⟩ := cut_separates_marks G conn e S small c onRest splits
  have left := survives_at_unmarked G e uz uz.ne.symm vz.ne.symm
  have right := survives_at_unmarked G e vz uz.ne.symm vz.ne.symm
  exact diff ((onRest _ u _ disjoint left).trans (onRest _ v _ disjoint right).symm)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The other three edges of a genuine square meet each two-vertex
separator on at least one of their two interior vertices. -/
theorem square_separator_hits_route (conn : VertexConnectivity G 3) (e : G.edgeSet)
    (S : Finset V) (small : S.card<3) (c : V → Bool) (onRest : agreesOutside (eraseEdge G e) S c)
    (splits : ∃ x∉S,∃ y∉S,c x≠c y) (a b : V)
    (ua : G.Adj e.val.out.1 a) (ab : G.Adj a b) (vb : G.Adj e.val.out.2 b)
    (av : a≠e.val.out.2) (bu : b≠e.val.out.1) : a∈S ∨ b∈S := by
  by_contra! avoids
  obtain ⟨u,v,diff⟩ := cut_separates_marks G conn e S small c onRest splits
  have left := survives_at_unmarked G e ua ua.ne.symm av
  have mid := survives_at_unmarked G e ab bu vb.ne.symm
  have right := survives_at_unmarked G e vb bu vb.ne.symm
  exact diff (((onRest _ u _ avoids.1 left).trans (onRest _ avoids.1 _ avoids.2 mid)).trans
    (onRest _ v _ avoids.2 right).symm)

theorem proper_cut_four (rigid : VertexConnectivity G 3) (no : NoThreeCut G) (S : Finset V)
    (inside : 2≤S.card) (outside : 2≤Sᶜ.card) : 4≤(crossEdges G S Sᶜ).card := by
  by_contra! few
  have large := shore_large G rigid S inside outside (by omega)
  let B := (crossEdges G S Sᶜ).image Prod.fst
  have sub : B⊆S := by
    rintro _ hb
    obtain ⟨p,h,rfl⟩ := mem_image.mp hb
    exact ((cross_mem G).mp h).1
  have inc : B.card≤(crossEdges G S Sᶜ).card := card_image_le
  have limit := no S inside outside
  obtain ⟨x,hx,good⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card<S.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<Sᶜ.card)
  have constant (a : V) (ha : a∉B) (b : V) (hb : b∉B) (ab : G.Adj a b) :
      decide (a∈S)=decide (b∈S) := by
    apply decide_eq_decide.mpr
    constructor
    · intro as;by_contra bs
      exact ha (mem_image.mpr ⟨(a,b),(cross_mem G).mpr ⟨as,mem_compl.mpr bs,ab⟩,rfl⟩)
    · intro bs;by_contra as
      exact hb (mem_image.mpr ⟨(b,a),(cross_mem G).mpr ⟨bs,mem_compl.mpr as,ab.symm⟩,rfl⟩)
  have bad := rigid.2 B (by omega) _ constant x good y (fun h => mem_compl.mp hy (sub h))
  simp [hx,mem_compl.mp hy] at bad

theorem marked_deletion_proper_cut (rigid : VertexConnectivity G 3) (no : NoThreeCut G)
    (e : G.edgeSet) (S : Finset V) (inside : 2≤S.card) (outside : 2≤Sᶜ.card) :
    3≤(crossEdges (eraseEdge G e) S Sᶜ).card := by
  let p := if e.val.out.1∈S then e.val.out else e.val.out.swap
  have incl : crossEdges G S Sᶜ ⊆ insert p (crossEdges (eraseEdge G e) S Sᶜ) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,xy⟩ := (cross_mem G).mp h
    by_cases z : s(x,y)=e.val
    · apply mem_insert.mpr;left
      rcases Sym2.eq_iff.mp (z.trans e.val.out_eq.symm) with ⟨a,b⟩|⟨a,b⟩
      · change (x,y) = if e.val.out.1∈S then e.val.out else e.val.out.swap
        change x=e.val.out.1 at a
        change y=e.val.out.2 at b
        rw [ite_eq_left (a ▸ hx)]
        exact Prod.ext a b
      · change (x,y) = if e.val.out.1∈S then e.val.out else e.val.out.swap
        change x=e.val.out.2 at a
        change y=e.val.out.1 at b
        rw [ite_eq_right (b ▸ mem_compl.mp hy)]
        exact Prod.ext a b
    · exact mem_insert_of_mem ((cross_mem _).mpr ⟨hx,hy,(edge_survives G e _).mpr ⟨xy,z⟩⟩)
  have bound := card_le_card incl
  have step := card_insert_le p (crossEdges (eraseEdge G e) S Sᶜ)
  have large := proper_cut_four G rigid no S inside outside
  omega

/-- A proper three-edge cut in the actual deletion separates its
two marks. When the marks stay on the same shore, every crossing
edge of the parent survives. -/
theorem three_cut_separates_shores (rigid : VertexConnectivity G 3) (no : NoThreeCut G)
    (e : G.edgeSet) (S : Finset V) (inside : 2≤S.card) (outside : 2≤Sᶜ.card)
    (small : (crossEdges (eraseEdge G e) S Sᶜ).card≤3) :
    ¬(e.val.out.1∈S ↔ e.val.out.2∈S) := by
  intro both
  have inc : crossEdges G S Sᶜ ⊆ crossEdges (eraseEdge G e) S Sᶜ := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,xy⟩ := (cross_mem G).mp h
    apply (cross_mem _).mpr
    refine ⟨hx,hy,(edge_survives G e s(x,y)).mpr ⟨xy,?_⟩⟩
    intro gone
    rcases Sym2.eq_iff.mp (gone.trans e.val.out_eq.symm) with ⟨a,b⟩|⟨a,b⟩
    · change x=e.val.out.1 at a
      change y=e.val.out.2 at b
      exact mem_compl.mp hy (b.symm ▸ both.mp (a ▸ hx))
    · change x=e.val.out.2 at a
      change y=e.val.out.1 at b
      exact mem_compl.mp hy (b.symm ▸ both.mpr (a ▸ hx))
  have four := proper_cut_four G rigid no S inside outside
  have le := card_le_card inc
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- If each seam of a connected skeleton separates the two mark
owners, a single simple path contains every edge of the skeleton. -/
theorem seam_path (conn : G.Connected) (x y : V)
    (separated : ∀ e : G.edgeSet,¬(eraseEdge G e).Reachable x y) :
    ∃ p : G.Walk x y,p.IsPath ∧ ∀ e∈G.edgeSet,e∈p.edges := by
  obtain ⟨p,path,_⟩ := conn.exists_path_of_dist x y
  exact ⟨p,path,fun e h => p.mem_edges_of_not_reachable_deleteEdges (separated ⟨e,h⟩)⟩

end
end DistinctCycleLengths.V2.TwoState.Hull
