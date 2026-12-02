module
public import DistinctCycleLengths.RigidStandardInputs

/-! Both vertex shores of a nontrivial three-edge cut in a simple
3-connected graph are themselves 2-connected. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def crossEdges (A B : Finset V) := (A ×ˢ B).filter (fun z => G.Adj z.1 z.2)

omit [Fintype V] [DecidableEq V] in
theorem cross_mem {A B : Finset V} {x y : V} :
    (x,y) ∈ crossEdges G A B ↔ x∈A ∧ y∈B ∧ G.Adj x y := by
  simp [crossEdges,and_assoc]

theorem two_exits (rigid : VertexConnectivity G 3) (S U r : Finset V)
    (out : 2≤Sᶜ.card) (inc : U⊆S) (ur : Disjoint U r) (rr : r⊆S) (ban : r.card≤1)
    (non : U.Nonempty)
    (closed : ∀ x∈U, ∀ y∈S, y∉r → G.Adj x y → y∈U) :
    2 ≤ (crossEdges G U Sᶜ).card := by
  classical
  by_contra! small
  let T := (crossEdges G U Sᶜ).image Prod.snd
  have lt : T.card < 2 := card_image_le.trans_lt small
  have rem : (r∪T).card<3 := (card_union_le _ _).trans_lt (by omega)
  obtain ⟨x,hx⟩ := non
  obtain ⟨z,hz,avoid⟩ := exists_mem_notMem_of_card_lt_card (lt.trans_le out)
  have tx : x∉T := by
    intro hi
    obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp hi
    change b=x at eq
    exact (mem_compl.mp ((cross_mem G).mp hab).2.1) (eq.symm ▸ inc hx)
  let c (v : V) := decide (v∈U)
  have step (a b : V) (notb : b∉r∪T) (ab : G.Adj a b) (ha : a∈U) : b∈U := by
    by_cases hs : b∈S
    · exact closed a ha b hs (fun hr => notb (mem_union_left _ hr)) ab
    · exact False.elim (notb (mem_union_right _ (mem_image.mpr ⟨(a,b),
        (cross_mem G).mpr ⟨ha,mem_compl.mpr hs,ab⟩,rfl⟩)))
  have colours (a) (ha : a∉r∪T) (b) (hb : b∉r∪T) (ab : G.Adj a b) : c a=c b := by
    simp only [c,decide_eq_decide]
    exact ⟨step a b hb ab,step b a ha ab.symm⟩
  have xgood : x∉r∪T := by simp [(Finset.disjoint_left.mp ur hx),tx]
  have zgood : z∉r∪T := by
    have nz : z∉r := fun f => mem_compl.mp hz (rr f)
    simp [nz,avoid]
  have same := rigid.2 _ rem c colours x xgood z zgood
  simp [c,hx,show z∉U from fun h => mem_compl.mp hz (inc h)] at same

theorem three_cut_pigeonhole {S A B : Finset V} (few : (crossEdges G S Sᶜ).card≤3)
    (as : A⊆S) (bs : B⊆S) (ab : Disjoint A B)
    (l : 2≤(crossEdges G A Sᶜ).card) (rght : 2≤(crossEdges G B Sᶜ).card) : False := by
  have dis : Disjoint (crossEdges G A Sᶜ) (crossEdges G B Sᶜ) := by
    apply Finset.disjoint_left.mpr; rintro ⟨x,y⟩ h k
    exact Finset.disjoint_left.mp ab ((cross_mem G).mp h).1 ((cross_mem G).mp k).1
  have inc : crossEdges G A Sᶜ ∪ crossEdges G B Sᶜ ⊆ crossEdges G S Sᶜ := by
    rintro ⟨x,y⟩ h
    rcases mem_union.mp h with h|h
    · exact (cross_mem G).mpr ⟨as ((cross_mem G).mp h).1,((cross_mem G).mp h).2⟩
    · exact (cross_mem G).mpr ⟨bs ((cross_mem G).mp h).1,((cross_mem G).mp h).2⟩
  have h := (card_le_card inc).trans few
  rw [card_union_of_disjoint dis] at h
  omega

theorem cut_excludes_two_interior_sets (G3 : VertexConnectivity G 3) (S A B r : Finset V)
    (out : 2≤Sᶜ.card) (few : (crossEdges G S Sᶜ).card≤3)
    (as : A⊆S) (bs : B⊆S) (ar : Disjoint A r) (br : Disjoint B r) (ab : Disjoint A B)
    (rs : r⊆S) (card : r.card≤1) (left : A.Nonempty) (right : B.Nonempty)
    (closedA : ∀ x∈A, ∀ y∈S, y∉r → G.Adj x y → y∈A)
    (closedB : ∀ x∈B, ∀ y∈S, y∉r → G.Adj x y → y∈B) : False := by
  have l := two_exits G G3 S A r out as ar rs card left closedA
  have rght := two_exits G G3 S B r out bs br rs card right closedB
  exact three_cut_pigeonhole G few as bs ab l rght

theorem shore_large (G3 : VertexConnectivity G 3) (S : Finset V)
    (enough : 2≤S.card) (out : 2≤Sᶜ.card) (few : (crossEdges G S Sᶜ).card≤3) : 2<S.card := by
  by_contra! le
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (le_antisymm le enough)
  have one (a b : V) (ab : a≠b) (s : S={a,b}) : 2≤(crossEdges G {a} Sᶜ).card := by
    apply two_exits G G3 S {a} {b} out (by simp [s]) (by simp [ab]) (by simp [s]) (by simp) (by simp)
    intro v hv w hw miss _
    simpa only [s,mem_insert,mem_singleton,show w≠b from fun h => miss (mem_singleton.mpr h),or_false] using hw
  apply three_cut_pigeonhole G few (A := {x}) (B := {y}) (by simp [eq]) (by simp [eq]) (by simp [ne])
    (one x y ne eq) (one y x ne.symm (eq.trans (pair_comm ..)))

theorem shore_two_connected (G3 : VertexConnectivity G 3) (S : Finset V)
    (enough : 2≤S.card) (out : 2≤Sᶜ.card) (few : (crossEdges G S Sᶜ).card≤3) :
    VertexConnectivity (G.induce (S:Set V)) 2 := by
  classical
  refine ⟨by change 2<Fintype.card ↥S;rw [Fintype.card_coe];exact shore_large G G3 S enough out few,?_⟩
  intro r hr c col x hx y hy
  by_contra different
  let ban := r.map (Function.Embedding.subtype (fun v => v∈S))
  let part (b : Bool) := (univ.filter (fun z : ↥S => z∉r ∧ c z=b)).map
    (Function.Embedding.subtype (fun v => v∈S))
  have kept (u : ↥S) (b : Bool) : u.val∈part b ↔ u∉r ∧ c u=b := by simp [part]
  have removed (u : ↥S) : u.val∈ban ↔ u∈r := by simp [ban]
  have sub (b : Bool) : part b⊆S := by
    rintro _ h
    obtain ⟨z,_,rfl⟩ := mem_map.mp h
    exact z.property
  have ban_sub : ban⊆S := by
    rintro _ h
    obtain ⟨z,_,rfl⟩ := mem_map.mp h
    exact z.property
  have good (b : Bool) : Disjoint (part b) ban := by
    apply Finset.disjoint_left.mpr
    intro v hv hb
    let u : ↥S := ⟨v,sub b hv⟩
    exact ((kept u b).mp hv).1 ((removed u).mp hb)
  have dis : Disjoint (part (c x)) (part (c y)) := by
    apply Finset.disjoint_left.mpr;intro v hv hw
    let u : ↥S := ⟨v,sub _ hv⟩
    exact different (((kept u _).mp hv).2.symm.trans ((kept u _).mp hw).2)
  have closed (b : Bool) : ∀ u∈part b, ∀ v∈S, v∉ban → G.Adj u v → v∈part b := by
    intro u hu v hv nb adj
    let z : ↥S := ⟨u,sub b hu⟩
    let w : ↥S := ⟨v,hv⟩
    have hc := (kept z b).mp hu
    have fresh : w∉r := fun h => nb ((removed w).mpr h)
    exact (kept w b).mpr ⟨fresh,(col z hc.1 w fresh adj).symm.trans hc.2⟩
  exact cut_excludes_two_interior_sets G G3 S _ _ ban out few (sub _) (sub _) (good _) (good _)
    dis ban_sub (by simpa [ban] using show r.card≤1 by omega)
    ⟨x.val,(kept x _).mpr ⟨hx,rfl⟩⟩ ⟨y.val,(kept y _).mpr ⟨hy,rfl⟩⟩ (closed _) (closed _)

end DistinctCycleLengths.RigidApex
