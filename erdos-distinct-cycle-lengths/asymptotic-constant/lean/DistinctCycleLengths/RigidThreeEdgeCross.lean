module
public import DistinctCycleLengths.RigidThreeEdgeContacts

/-! A crossing between the two rails inside the graph with all three
marked edges deleted. Its interior avoids the rails and both ends of
the third edge are omitted. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} {u v x y : X}

theorem within_walk (p : G.Walk u v) {a b : X} (ha : a∈p.support) (hb : b∈p.support) :
    Within G {z | z∈p.support} a b := by
  let initial (z) (hz : z∈p.support) : Within G {q | q∈p.support} u z :=
    ⟨p.takeUntil z hz,fun _ hk => p.support_takeUntil_subset_support hz hk⟩
  exact (initial a ha).symm.trans (initial b hb)

theorem within_interior (p : G.Path u v) {a b : X} (ha : a∈support p) (hb : b∈support p)
    (au : a≠u) (av : a≠v) (bu : b≠u) (bv : b≠v) :
    Within G {z | z≠u ∧ z≠v} a b := by
  let t := p.val.tail
  have np : ¬p.val.Nil := by
    intro h; change a∈p.val.support at ha
    rw [Walk.nil_iff_support_eq.mp h] at ha; simp_all
  have starts : u :: t.support=p.val.support := Walk.cons_support_tail np
  have nt : ¬t.Nil := by
    intro h
    have eq := Walk.nil_iff_support_eq.mp h
    have same := t.end_mem_support
    rw [eq] at same
    change a∈p.val.support at ha
    rw [←starts,eq] at ha
    simp at ha same
    exact ha.elim au (fun eq => av (eq.trans same.symm))
  let q := t.dropLast
  have form : u::(q.support++[v])=p.val.support := by rw [←starts]; exact congrArg (u :: ·) (Walk.support_dropLast_concat nt)
  have nd := p.property.support_nodup
  rw [←form,List.nodup_cons,List.nodup_append'] at nd
  have get (z) (hz : z∈support p) (s : z≠u) (t : z≠v) : z∈q.support := by
    change z∈p.val.support at hz; simpa [←form,s,t] using hz
  apply (within_walk q (get _ ha au av) (get _ hb bu bv)).mono
  intro z hz
  exact ⟨fun h => nd.1 (List.mem_append_left _ (h ▸ hz)),fun h => nd.2.2.2 hz (by simp [h])⟩

theorem clean_between {D A B : Set X} {a b : X} (w : Within G D a b) (aa : a∈A) (bb : b∈B) :
    ∃ a'∈A,∃ b'∈B,∃ p : G.Path a' b',support p ⊆ D ∧
      (∀ z∈support p,z∈A → z=a') ∧ (∀ z∈support p,z∈B → z=b') := by
  obtain ⟨w,good⟩ := w
  obtain ⟨b',hb,q,sub,only⟩ := trim_to B w.toPath.val w.toPath.property bb
  obtain ⟨a',ha,r,inc,stop⟩ := trim_to A q.val.reverse q.property.reverse aa
  let p : G.Path a' b' := ⟨_,r.property.reverse⟩
  have same : support p=support r := by ext; simp [support,p]
  have iq {z} (hz : z∈support r) : z∈support q := by simpa [support] using inc hz
  exact ⟨a',ha,b',hb,p,fun z hz => good z (w.support_toPath_subset_support (sub (iq (same.subset hz)))),
    fun z hz => stop z (same.subset hz),fun z hz => only z (iq (same.subset hz))⟩

variable {e f : Sym2 X} (R : Rails G e f)
structure Cross (R : Rails G e f) (x y : X) where
  a : X
  b : X
  top : a∈support R.top
  bot : b∈support R.bottom
  path : G.Path a b
  safe : ∀z∈support path,z≠x ∧ z≠y
  first : ∀z∈support path,z∈support R.top → z=a
  last : ∀z∈support path,z∈support R.bottom → z=b
  left_unused : e∉path.val.edges
  right_unused : f∉path.val.edges

variable [Fintype X]
theorem cross_exists (conn : VertexConnectivity G 3) (edge : G.Adj x y)
    (xo : x∉support R.top ∪ support R.bottom) (yo : y∉support R.top ∪ support R.bottom)
    (lt : R.a≠R.c) (lb : R.b≠R.d) (ef : e≠f) (bad : ¬TripleCycle G e f s(x,y))
    (connected : (G.deleteEdges {e,f,s(x,y)}).Connected) : Nonempty (Cross R x y) := by
  classical
  let H := G.deleteEdges {e,f,s(x,y)}
  have leH : H≤G := fun _ _ h => (deleteEdges_adj.mp h).1
  let t := ((connected x y).some).toPath
  let p : G.Path x y := ⟨t.val.mapLe leH,t.property.mapLe _⟩
  have same : support t=support p := by ext; simp [p,support]
  have omits (i : Sym2 X) (hi : i∈({e,f,s(x,y)}:Set (Sym2 X))) {a b : X} (w : H.Walk a b) : i∉w.edges := by
    intro h
    have mem := w.edges_subset_edgeSet h
    rw [show H.edgeSet=G.edgeSet \ {e,f,s(x,y)} by exact SimpleGraph.edgeSet_deleteEdges ..] at mem
    exact mem.2 hi
  have off : s(x,y)∉p.val.edges := by simpa [p] using omits _ (by simp) t.val
  obtain ⟨a,ha,atop⟩ := Set.not_disjoint_iff.mp (touch_top R conn edge xo yo lt ef bad p off)
  have flipx : x∉support R.flipSide.top∪support R.flipSide.bottom := by simpa [Rails.flipSide,Set.union_comm] using xo
  have flipy : y∉support R.flipSide.top∪support R.flipSide.bottom := by simpa [Rails.flipSide,Set.union_comm] using yo
  obtain ⟨b,hb,bbot⟩ := Set.not_disjoint_iff.mp (touch_top R.flipSide conn edge flipx flipy lb ef bad p off)
  have reach := within_interior t (same.symm.subset ha) (same.symm.subset hb)
    (fun h => xo (Or.inl (h ▸ atop))) (fun h => yo (Or.inl (h ▸ atop)))
    (fun h => xo (Or.inr (h ▸ bbot))) (fun h => yo (Or.inr (h ▸ bbot)))
  obtain ⟨a',ha',b',hb',q,sub,first,last⟩ := clean_between (A:=support R.top) (B:=support R.bottom) reach atop bbot
  let q' : G.Path a' b' := ⟨q.val.mapLe leH,q.property.mapLe _⟩
  have eq : support q'=support q := by ext; simp [q',support]
  exact ⟨⟨a',b',ha',hb',q',fun _ hz => sub (eq.subset hz),fun z hz => first z (eq.subset hz),
    fun z hz => last z (eq.subset hz),by simpa [q'] using omits e (by simp) q.val,
    by simpa [q'] using omits f (by simp) q.val⟩⟩

end DistinctCycleLengths.RigidApex.ThreeEdges
