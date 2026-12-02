module
public import DistinctCycleLengths.RigidThreeCut
public import DistinctCycleLengths.RigidTwoPaths

/-! Every edge belongs to one of the two induced graphs or to the ordered
left-to-right cut. This labelling determines the rank and the marked cycles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

abbrev sideGraph := G.induce (S : Set V)
abbrev sideLabel : (sideGraph G S).edgeSet ↪ G.edgeSet :=
  (SimpleGraph.Embedding.induce (G := G) (S:Set V)).mapEdgeSet

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem side_vertices (e : (sideGraph G S).edgeSet) {z : V} (hz : z∈(sideLabel G S e).val) : z∈S := by
  obtain ⟨u,_,rfl⟩ := Sym2.mem_map.mp hz
  exact u.property

def crossingLabel (t : ↥(crossEdges G S Sᶜ)) : G.edgeSet :=
  ⟨s(t.val.1,t.val.2),((cross_mem G).mp t.property).2.2⟩

def splitLabel : ((sideGraph G S).edgeSet ⊕ (sideGraph G Sᶜ).edgeSet) ⊕ ↥(crossEdges G S Sᶜ) → G.edgeSet :=
  Sum.elim (Sum.elim (sideLabel G S) (sideLabel G Sᶜ)) (crossingLabel G S)

theorem splitLabel_surjective : Function.Surjective (splitLabel G S) := by
  rintro ⟨t,ht⟩
  induction t using Sym2.ind with
  | _ x y =>
    change G.Adj x y at ht
    by_cases hx : x∈S <;> by_cases hy : y∈S
    · exact ⟨.inl (.inl ⟨s((⟨x,hx⟩ : ↥S),⟨y,hy⟩),ht⟩),rfl⟩
    · exact ⟨.inr ⟨(x,y),(cross_mem G).mpr ⟨hx,mem_compl.mpr hy,ht⟩⟩,rfl⟩
    · exact ⟨.inr ⟨(y,x),(cross_mem G).mpr ⟨hy,mem_compl.mpr hx,ht.symm⟩⟩,Subtype.ext (Sym2.eq_swap ..)⟩
    · exact ⟨.inl (.inr ⟨s((⟨x,mem_compl.mpr hx⟩ : ↥(Sᶜ)),⟨y,mem_compl.mpr hy⟩),ht⟩),rfl⟩

theorem splitLabel_injective : Function.Injective (splitLabel G S) := by
  have lR (p : (sideGraph G S).edgeSet) (q : (sideGraph G Sᶜ).edgeSet) :
      sideLabel G S p ≠ sideLabel G Sᶜ q := by
    intro eq
    let a := (sideLabel G S p).val.out.1
    have h : a∈(sideLabel G S p).val := (sideLabel G S p).val.out_eq ▸ Sym2.mem_mk_left _ _
    exact mem_compl.mp (side_vertices G Sᶜ q (eq ▸ h)) (side_vertices G S p h)
  have lC (p : (sideGraph G S).edgeSet) (t : ↥(crossEdges G S Sᶜ)) :
      sideLabel G S p ≠ crossingLabel G S t := by
    intro eq
    have hy : t.val.2 ∈ (sideLabel G S p).val := eq ▸ Sym2.mem_mk_right _ _
    exact mem_compl.mp ((cross_mem G).mp t.property).2.1 (side_vertices G S p hy)
  have rC (p : (sideGraph G Sᶜ).edgeSet) (t : ↥(crossEdges G S Sᶜ)) :
      sideLabel G Sᶜ p ≠ crossingLabel G S t := by
    intro eq
    have hx : t.val.1 ∈ (sideLabel G Sᶜ p).val := eq ▸ Sym2.mem_mk_left _ _
    exact mem_compl.mp (side_vertices G Sᶜ p hx) ((cross_mem G).mp t.property).1
  rintro ((p|p)|p) ((q|q)|q) eq
  · exact congrArg (fun t => Sum.inl (Sum.inl t)) ((sideLabel G S).injective eq)
  · exact (lR p q eq).elim
  · exact (lC p q eq).elim
  · exact (lR q p eq.symm).elim
  · exact congrArg (fun t => Sum.inl (Sum.inr t)) ((sideLabel G Sᶜ).injective eq)
  · exact (rC p q eq).elim
  · exact (lC q p eq.symm).elim
  · exact (rC q p eq.symm).elim
  · have se : s(p.val.1,p.val.2)=s(q.val.1,q.val.2) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp se with ⟨a,b⟩|⟨a,_⟩
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext a b))
    · exact (mem_compl.mp ((cross_mem G).mp q.property).2.1 (a ▸ ((cross_mem G).mp p.property).1)).elim

def cutEquiv := Equiv.ofBijective (splitLabel G S) ⟨splitLabel_injective G S,splitLabel_surjective G S⟩

theorem cross_card : (crossEdges G Sᶜ S).card = (crossEdges G S Sᶜ).card := by
  let sw : ↥(crossEdges G Sᶜ S) ≃ ↥(crossEdges G S Sᶜ) := {
    toFun := fun p => ⟨p.val.swap,(cross_mem G).mpr ⟨((cross_mem G).mp p.property).2.1,
      ((cross_mem G).mp p.property).1,((cross_mem G).mp p.property).2.2.symm⟩⟩
    invFun := fun p => ⟨p.val.swap,(cross_mem G).mpr ⟨((cross_mem G).mp p.property).2.1,
      ((cross_mem G).mp p.property).1,((cross_mem G).mp p.property).2.2.symm⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr sw

end DistinctCycleLengths.RigidApex
