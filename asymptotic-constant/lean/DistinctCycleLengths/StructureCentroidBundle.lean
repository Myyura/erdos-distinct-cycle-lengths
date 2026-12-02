module
public import DistinctCycleLengths.StructureParallelReroot

/-! Constructing the parallel presentation from an actual centroid view.
For a grouped simple skeleton the rank detected on an edge is exactly
the rank of its whole class, which justifies changing the centre. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees RigidApex Mesh Mesh.Subdivision
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (C : CentroidView G)

def two_vertex_presentation (card : Fintype.card C.verts=2) : ParallelPresentation G := by
  let v := Fintype.equivOfCardEq (α:=C.verts) (β:=Bool) (by simpa using card)
  let k (i : C.edges) := onEnds v (C.graph i)
  let rev : EndpointIso k C.graph := ⟨Equiv.refl _,v.symm,fun e => by simp [k,onEnds]⟩
  exact {
    J := C.edges
    B := C.B
    W := C.W
    poles := k
    polesNe := fun i => v.injective.ne (C.noloop i)
    net := C.net
    iso := (rev.expand C.net).trans C.output
    whole := C.netWhole
    closed := C.netBico
    noloop := C.netNonloop
    balanced := C.balanced }

variable {J X : Type} {k : J→X×X} [Fintype J] [Fintype X] (D : Bundling C.graph k)
def classOfTag (j : J) (ne : (k j).1≠(k j).2) : ParallelClass C.graph where
  a := D.vert (k j).1
  b := D.vert (k j).2
  ne := D.vert.injective.ne ne
  labels := univ.filter (fun i => D.tag i=j)
  ends i hi := by
    have h := D.ends i
    rw [(mem_filter.mp hi).2] at h
    rcases h with h|h
    · exact Or.inl h.symm
    · exact Or.inr (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)

omit [Fintype J] [Fintype X] in
theorem tag_rank (j : J) (ne : (k j).1≠(k j).2) :
    (classOfTag C D j ne).classRank C.net=labelledRank (D.grouped C.net j) := by
  apply Eq.trans _ (composed_rank D.poles (fun z => C.net (D.representation.edge z)) j).symm
  unfold ParallelClass.classRank
  let S := univ.filter (fun i => D.tag i=j)
  let e : D.Fiber j ≃ ↥S := Equiv.subtypeEquivProp (by funext i; simp [S])
  have base : labelledRank (D.poles j) = (S.card:ℤ)-1 := by
    simp only [labelledRank,Fintype.card_congr e,Fintype.card_coe,External,Fintype.card_sum,Fintype.card_pempty,Fintype.card_bool]
    omega
  rw [base]
  change (S.card:ℤ)-1+(∑ i∈S,labelledRank (C.net i)) = _+(∑ a : D.Fiber j,labelledRank (C.net a.val))
  rw [← sum_coe_sort S]
  exact congrArg (_+·) (e.sum_comp (fun a => labelledRank (C.net a.val))).symm

def heavy_presentation (three : 3≤Fintype.card C.verts) (j : J) (ne : (k j).1≠(k j).2)
    (heavy : labelledRank G-1 ≤ 2*labelledRank (D.grouped C.net j)) : ParallelPresentation G := by
  let P := classOfTag C D j ne
  exact P.balancedPresentation C.net C.output C.bico C.noloop (P.third_of_three three)
    C.netWhole C.netBico C.netNonloop C.balanced ((tag_rank C D j ne).symm ▸ heavy)

end
end DistinctCycleLengths.Structure
