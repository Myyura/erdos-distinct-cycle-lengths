module
public import DistinctCycleLengths.StructureRetainedRim
public import DistinctCycleLengths.StructureRimCount

/-! Base edges adjacent to the parent mark are bounded by the two
degrees in the graph with the apex removed. All remaining positive
base children have positive excess and are disjoint from the mark. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure.MarkedRim
open Finset RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {P : Type} {d n : ℕ} {G : Edges d n} {x y : Fin n} (D : MarkedRigid G x y)
variable (v : Fin D.F.n) (N : P→Network) (idx : Fin d→P)
variable (T : SimpleGraph (Off v)) (sub : T≤Deleted D.F.graph v)

def original (e : T.edgeSet) := nonspoke D.F.graph v (label D v T sub e)
def touch (w : Fin D.F.n) := univ.filter (fun e : T.edgeSet => w∈(original D v T sub e).val)

theorem touches (max : D.F.graph.degree v=RigidApex.maxDegree D.F.graph) (w : Fin D.F.n) :
    (touch D v T sub w).card≤2*apexNumber D.F.graph := by
  let F := D.F.graph
  let Y := Deleted F v
  let a := apexNumber F
  have dw (z : Off v) : Y.degree z≤2*a := by
    have h := (rigid_apex_skeleton F D.F.rigid v).2.2.1 z
    have r := (rigid_apex_skeleton F D.F.rigid v).2.1
    have ra := rim_apex D.F v max
    change RigidApex.rank Y=_ at r ra
    change (Y.degree z : ℤ)≤_ at h
    change _≤2*(apexNumber D.F.graph)
    omega
  let s := touch D v T sub w
  have src {e : T.edgeSet} (he : e∈s) : ∃ z : Off v,z∈e.val ∧ z.val=w :=
    Sym2.mem_map.mp (mem_filter.mp he).2
  by_cases eq : w=v
  · have empty : s=∅ := eq_empty_iff_forall_notMem.mpr fun _ he =>
      let ⟨z,_,hz⟩ := src he
      z.property (hz.trans eq)
    change s.card≤_
    simp [empty]
  · let z : Off v := ⟨w,eq⟩
    let f (e : ↥s) : ↥(Y.incidenceFinset z) := ⟨e.val.val,by
      obtain ⟨q,hq,eq⟩ := src e.property
      have same : q=z := Subtype.ext eq
      exact SimpleGraph.mem_incidenceFinset.mpr ⟨edgeSet_mono sub e.val.property,same ▸ hq⟩⟩
    have inj : Function.Injective f := fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun u : ↥(Y.incidenceFinset z) => u.val) eq))
    have card := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,Fintype.card_coe,Y.card_incidenceFinset_eq_degree] at card
    exact card.trans (dw z)

def off := univ.filter (fun j : Fin d =>
    disjointEdges D.F.graph D.mark (D.child j) ∧ 0<(N (idx j)).excess)

theorem bad_bound (max : D.F.graph.degree v=RigidApex.maxDegree D.F.graph) :
    (bad D v N idx T sub).card ≤ (off D N idx).card+4*apexNumber D.F.graph+1 := by
  let B := bad D v N idx T sub
  let p := ends D.F.graph D.mark
  let S := (touch D v T sub p.1)∪(touch D v T sub p.2)
  have cap : S.card≤4*apexNumber D.F.graph := by
    have l := touches D v T sub max p.1
    have r := touches D v T sub max p.2
    have both := card_union_le (touch D v T sub p.1) (touch D v T sub p.2)
    change S.card≤_ at both
    omega
  have other : (B\S).card≤(off D N idx).card+1 := by
    apply count_with_mark _ _ ⟨number D v T sub,number_inj D v T sub⟩
    intro e he
    obtain ⟨bad,far⟩ := mem_sdiff.mp he
    by_cases zero : number D v T sub e=0
    · exact Or.inl zero
    · let j := (number D v T sub e).pred zero
      have eq : number D v T sub e=j.succ := (Fin.succ_pred _ zero).symm
      have edge : D.child j=original D v T sub e := child_index D v (.inl (label D v T sub e)) zero
      have dis : disjointEdges D.F.graph D.mark (D.child j) := by
        intro u inside inc
        have pair : s(p.1,p.2)=D.mark.val := D.mark.val.out_eq
        rw [←pair] at inside
        rw [edge] at inc
        rcases Sym2.mem_iff.mp inside with rfl|rfl
        · exact far (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,inc⟩))
        · exact far (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,inc⟩))
      have pos : 0<(N (idx j)).rank := Nat.pos_of_ne_zero fun z =>
        (mem_filter.mp bad).2 ⟨j,eq,z⟩
      have supply := (N (idx j)).rank_lt_paths
      exact Or.inr ⟨j,mem_filter.mpr ⟨mem_univ _,dis,by unfold Network.excess; omega⟩,eq⟩
  have covered : B⊆(B\S)∪S := by intro e he; by_cases h : e∈S <;> simp [he,h]
  have sum := (card_le_card covered).trans (card_union_le ..)
  change B.card≤_
  omega

end DistinctCycleLengths.Structure.MarkedRim
