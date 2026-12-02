module
public import DistinctCycleLengths.StructureForestRank
public import DistinctCycleLengths.StructureRigidSeparator

/-! A partition of skeleton edges induces a partition of all real edges of
the expanded networks. The two ranks are bounded by their actual ambient
nonforest edges, and only shared skeleton vertices can create rank loss. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.EarCount RigidApex TwoTrees
open scoped Classical
variable {m n : ℕ} (G : Edges m n)
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def networkPart (own : Fin m → I) (S : Finset I) : Part G :=
  let A := univ.filter (fun e => own e ∈ S)
  ⟨A,support G A,fun _ he =>
    ⟨mem_union_left _ (mem_image_of_mem _ he),mem_union_right _ (mem_image_of_mem _ he)⟩⟩

def networkWeight (own : Fin m → I) (T : Finset (Fin m)) (i : I) :=
  ((univ \ T).filter (fun e => own e=i)).card

omit [Fintype I] in
theorem chord_weight (own : Fin m → I) (T : Finset (Fin m)) (S : Finset I) :
    ((networkPart G own S).edges \ T).card = ∑ i ∈ S,networkWeight own T i := by
  rw [show (∑ i ∈ S,networkWeight own T i) = _ from sum_card_fiberwise_eq_card_filter (univ \ T) S own]
  congr 1
  ext e; simp [networkPart,and_comm]

omit [DecidableEq X] in
theorem part_boundary (g : I → X × X) (own : Fin m → I) (base : X → Fin n)
    (cross : ∀ e f x, incident G e x → incident G f x → own e ≠ own f →
      ∃ y,base y=x ∧ incident g (own e) y ∧ incident g (own f) y) (S : Finset I) :
    (networkPart G own S).verts ∩ (networkPart G own (univ \ S)).verts ⊆ (boundary g S).image base := by
  have occurrence (U : Finset I) {x} (hx : x ∈ (networkPart G own U).verts) :
      ∃ e, own e ∈ U ∧ incident G e x := by
    rcases mem_union.mp hx with l|r
    · obtain ⟨e,he,eq⟩ := mem_image.mp l
      exact ⟨e,(mem_filter.mp he).2,Or.inl eq⟩
    · obtain ⟨e,he,eq⟩ := mem_image.mp r
      exact ⟨e,(mem_filter.mp he).2,Or.inr eq⟩
  intro x hx
  obtain ⟨e,he,ie⟩ := occurrence _ (mem_inter.mp hx).1
  obtain ⟨f,hf,jf⟩ := occurrence _ (mem_inter.mp hx).2
  have no := (mem_sdiff.mp hf).2
  obtain ⟨y,eq,a,b⟩ := cross e f x ie jf (fun eq => no (eq ▸ he))
  refine mem_image.mpr ⟨y,?_,eq⟩
  simp only [boundary,mem_filter,mem_univ,true_and]
  exact ⟨⟨_,he,a⟩,_,no,b⟩

omit [DecidableEq X] in
theorem network_partition (g : I → X × X) (own : Fin m → I) (base : X → Fin n)
    (cross : ∀ e f x, incident G e x → incident G f x → own e ≠ own f →
      ∃ y,base y=x ∧ incident g (own e) y ∧ incident g (own f) y)
    (T : Finset (Fin m)) (ind : Independent G T) (S : Finset I) :
    let P := networkPart G own S
    let R := networkPart G own (univ \ S)
    Disjoint P.edges R.edges ∧ P.union R=networkPart G own univ ∧
    P.rank ≤ (∑ i ∈ S,networkWeight own T i : ℕ) ∧
    R.rank ≤ (∑ i ∈ univ \ S,networkWeight own T i : ℕ) ∧
    (P.union R).rank ≤ P.rank+R.rank+((boundary g S).card - 1 : ℕ) := by
  dsimp only
  let P := networkPart G own S
  let R := networkPart G own (univ \ S)
  have ds : Disjoint P.edges R.edges := disjoint_left.mpr
    (fun e he hf => (mem_sdiff.mp (mem_filter.mp hf).2).2 (mem_filter.mp he).2)
  have cover : P.edges ∪ R.edges = (networkPart G own univ).edges := by
    ext e; simp [P,R,networkPart]; tauto
  have extParts (A B : Part G) (e : A.edges=B.edges) (v : A.verts=B.verts) : A=B := by
    cases A; cases B; simp_all
  have EQ : P.union R = networkPart G own univ := by
    apply extParts _ _ cover
    change support G P.edges ∪ support G R.edges = support G (networkPart G own univ).edges
    rw [←cover]
    simp [support,image_union]; grind
  have size := (card_le_card (part_boundary G g own base cross S)).trans card_image_le
  have low := partition_rank P R ds
  rw [←chord_weight,←chord_weight]
  refine ⟨ds,EQ,rank_le_nonforest P ind,rank_le_nonforest R ind,?_⟩
  exact low.trans (add_le_add_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right size 1)) _)

variable {B W : I → Type*} (g : I → X × X)
variable (N : (i : I) → B i → External (W i) × External (W i))

omit [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] in
/-- A shared endpoint of two different private networks must be an actual
common skeleton vertex. This includes parallel and oppositely oriented edges. -/
theorem expansion_interface (i j : I) (e : B i) (f : B j) (x : X ⊕ Private W)
    (hi : incident (expand g N) ⟨i,e⟩ x) (hj : incident (expand g N) ⟨j,f⟩ x) (ne : i≠j) :
    ∃ y,Sum.inl y=x ∧ incident g i y ∧ incident g j y := by
  have info (k : I) (d : B k) (h : incident (expand g N) ⟨k,d⟩ x) :
      (∃ y,Sum.inl y=x ∧ incident g k y) ∨ ∃ w : W k,Sum.inr ⟨k,w⟩=x := by
    have portCase (z : External (W k)) (eq : port g k z=x) :
        (∃ y,Sum.inl y=x ∧ incident g k y) ∨ ∃ w : W k,Sum.inr ⟨k,w⟩=x := by
      rcases z with b|w
      · cases b
        · exact Or.inl ⟨_,eq,Or.inl rfl⟩
        · exact Or.inl ⟨_,eq,Or.inr rfl⟩
      · exact Or.inr ⟨w,eq⟩
    exact h.elim (portCase _) (portCase _)
  rcases info i e hi with ⟨y,rfl,a⟩|⟨w,rfl⟩
  · rcases info j f hj with ⟨y',eq,b⟩|⟨w,eq⟩
    · exact ⟨y,rfl,a,Sum.inl.inj eq ▸ b⟩
    · contradiction
  · rcases info j f hj with ⟨y,eq,_⟩|⟨v,eq⟩
    · contradiction
    · exact (ne (congrArg Sigma.fst (Sum.inr.inj eq)).symm).elim

end DistinctCycleLengths.Structure
