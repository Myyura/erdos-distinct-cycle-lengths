module
public import DistinctCycleLengths.RigidThreeEdgeReroute

/-! A separator of order at most one blocks the approaches from an
off-cycle edge to one side of the rails, while the opposite side is
deleted. Otherwise two disjoint approaches replace a top segment. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset HadwigerLean
open scoped Classical
variable {X : Type*} {G : SimpleGraph X} {x y : X}

def without (G : SimpleGraph X) (B : Set X) : SimpleGraph X where
  Adj a b := G.Adj a b ∧ a∉B ∧ b∉B
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

theorem without_le (B : Set X) : without G B ≤ G := fun _ _ h => h.1

theorem without_support {B : Set X} (p : (without G B).Walk x y) (start : x∉B) :
    ∀ z∈p.support,z∉B := by
  induction p with
  | nil => simpa using start
  | cons e p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact start
    · exact ih e.2.2 z hz

def SeparatesAvoiding (G : SimpleGraph X) (A B D : Set X) (Q : Finset X) :=
  ∀ a∈A,∀ b∈B,∀ p : G.Path a b,Disjoint (support p) D → ∃ z∈Q,z∈support p

theorem lift_separator [DecidableEq X] (A B : Finset X) (D : Set X) {Q : Finset X}
    (h : SetMenger.IsABSeparator (without G D) A B Q) :
    SeparatesAvoiding G A B D Q := by
  intro a ha b hb p sep
  have ok (d) (hd : d∈p.val.edges) : d∈(without G D).edgeSet := by
    induction d using Sym2.inductionOn with
    | _ u v =>
      exact ⟨p.val.adj_of_mem_edges hd,Set.disjoint_left.mp sep (p.val.fst_mem_support_of_mem_edges hd),
        Set.disjoint_left.mp sep (p.val.snd_mem_support_of_mem_edges hd)⟩
  let q : (without G D).Path a b := ⟨p.val.transfer _ ok,p.property.transfer ok⟩
  obtain ⟨z,hz,hit⟩ := h a ha b hb q
  exact ⟨z,hz,by simpa [support,pathVertexSet,q] using hit⟩

theorem trim_to (B : Set X) (p : G.Walk x y) (hp : p.IsPath) (hy : y∈B) :
    ∃ b∈B,∃ q : G.Path x b,(support q ⊆ {z | z∈p.support}) ∧ ∀ z∈support q,z∈B → z=b := by
  classical
  induction p with
  | nil => exact ⟨_,hy,⟨.nil,Walk.IsPath.nil⟩,fun _ h => h,by simp [support]⟩
  | @cons a c y edge t ih =>
    by_cases h : a∈B
    · exact ⟨_,h,⟨.nil,Walk.IsPath.nil⟩,(by simp [support]),by simp [support]⟩
    · obtain ⟨b,hb,q,sub,final⟩ := ih hp.of_cons hy
      have head : a∉q.val.support := fun hz => (Walk.cons_isPath_iff ..).mp hp |>.2 (sub hz)
      refine ⟨b,hb,⟨.cons edge q.val,(Walk.cons_isPath_iff ..).mpr ⟨q.property,head⟩⟩,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub hz)
      · intro z hz zB
        rcases List.mem_cons.mp hz with rfl|hz
        · contradiction
        · exact final z hz zB

variable {a b c d : X}
theorem path_across (P : G.Path a x) (Q : G.Path b y) (sep : Disjoint (support P) (support Q))
    (edge : G.Adj a b) : ∃ p : G.Path x y,s(a,b)∈p.val.edges ∧ support p=support P∪support Q := by
  let t := P.val.reverse.append (.cons edge Q.val)
  have hp : t.IsPath := by
    rw [Walk.isPath_def]
    rw [show t.support = P.val.reverse.support ++ Q.val.support by simp [t,Walk.support_append]]
    apply P.property.reverse.support_nodup.append Q.property.support_nodup
    intro z hz hq
    exact Set.disjoint_left.mp sep (by simpa [support] using hz) hq
  refine ⟨⟨t,hp⟩,by simp [t,Walk.edges_append],?_⟩
  ext z
  simp [support,t,Walk.mem_support_append_iff]
  have head : a∈P.val.support := P.val.start_mem_support
  grind

variable {e f : Sym2 X} (R : Rails G e f)
theorem disjoint_approaches (edge : G.Adj x y) (P : G.Path x a) (Q : G.Path y b)
    (sep : Disjoint (support P) (support Q)) (ha : a∈support R.top) (hb : b∈support R.top)
    (poff : Disjoint (support P) (support R.bottom)) (qoff : Disjoint (support Q) (support R.bottom))
    (ef : e≠f) : TripleCycle G e f s(x,y) := by
  obtain ⟨a',ha',p,pin,lastP⟩ := trim_to (support R.top) P.val P.property ha
  obtain ⟨b',hb',q,qin,lastQ⟩ := trim_to (support R.top) Q.val Q.property hb
  have ds : Disjoint (support p) (support q) := sep.mono pin qin
  have ne : a'≠b' := fun eq => Set.disjoint_left.mp ds p.val.end_mem_support (eq ▸ q.val.end_mem_support)
  obtain ⟨w,mark,eq⟩ := path_across p q ds edge
  apply reroute_top R ha' hb' ne w _ _ ef mark
  · intro z hz h
    rw [eq] at hz
    exact hz.elim (fun l => Or.inl (lastP z l h)) (fun r => Or.inr (lastQ z r h))
  · rw [eq,Set.disjoint_union_left]
    exact ⟨poff.mono_left pin,qoff.mono_left qin⟩

variable [Fintype X] [DecidableEq X]
theorem rail_barrier (edge : G.Adj x y) (xo : x∉support R.bottom) (yo : y∉support R.bottom)
    (ef : e≠f) (bad : ¬TripleCycle G e f s(x,y)) :
    ∃ Q : Finset X,Q.card≤1 ∧ SeparatesAvoiding G {x,y} (support R.top) (support R.bottom) Q := by
  classical
  let D := support R.bottom
  let A : Finset X := {x,y}
  let B := R.top.val.support.toFinset
  have neg (link : ∃ (P : IndexedPairs (Fin 2) X) (L : IndexedLinkage (without G D) P),
      SetMenger.IsABLinkage L A B) : False := by
    obtain ⟨P,L,start,finish⟩ := link
    obtain ⟨i,j,diff,si,sj⟩ := ordered_two P.start L.start_injective (fun k => by simpa [A] using start k)
    let p := L.path i
    let q := L.path j
    let s : G.Path x (P.finish i) := ⟨(p.val.mapLe (without_le D)).copy si rfl,
      (Walk.isPath_copy ..).mpr (p.property.mapLe _)⟩
    let t : G.Path y (P.finish j) := ⟨(q.val.mapLe (without_le D)).copy sj rfl,
      (Walk.isPath_copy ..).mpr (q.property.mapLe _)⟩
    have ps : support s=pathVertexSet p := by ext; simp [support,s,pathVertexSet]
    have qt : support t=pathVertexSet q := by ext; simp [support,t,pathVertexSet]
    have so : Disjoint (support s) D := Set.disjoint_left.mpr (fun z hz => without_support p.val (si ▸ xo) z (ps.subset hz))
    have toff : Disjoint (support t) D := Set.disjoint_left.mpr (fun z hz => without_support q.val (sj ▸ yo) z (qt.subset hz))
    exact bad (disjoint_approaches R edge s t (by rw [ps,qt]; exact L.disjoint diff)
      (by simpa [B,support] using finish i) (by simpa [B,support] using finish j) so toff ef)
  obtain ⟨Q,sep,small⟩ : ∃ Q : Finset X, SetMenger.IsABSeparator (without G D) A B Q ∧ Q.card<2 := by
    by_contra! h
    exact neg (SetMenger.exists_linkage_of_separator_lower_bound _ _ _ _ h)
  exact ⟨Q,by omega,by simpa [A,B,support,D] using lift_separator A B D sep⟩

end DistinctCycleLengths.RigidApex.ThreeEdges
