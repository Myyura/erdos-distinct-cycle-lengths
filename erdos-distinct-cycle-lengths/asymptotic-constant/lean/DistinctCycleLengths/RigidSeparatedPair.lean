module
public import DistinctCycleLengths.RigidCutLabels

/-! The independent-edge bound for every pair contained in a three-edge
cut. Independent terminal paths on the two sides account for the entire
connected Euler rank minus one. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision TwoTrees
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (S : Finset V)

def shoreVertex : (↥S ⊕ ↥(Sᶜ)) ↪ V where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change a.val=b.val at eq
      exact (mem_compl.mp b.property (eq ▸ a.property)).elim
    · change a.val=b.val at eq
      exact (mem_compl.mp a.property (eq.symm ▸ b.property)).elim
    · exact congrArg Sum.inr (Subtype.ext eq)

variable (p q : ↥(crossEdges G S Sᶜ))
abbrev inShore (t : ↥(crossEdges G S Sᶜ)) : ↥S := ⟨t.val.1,((cross_mem G).mp t.property).1⟩
abbrev outShore (t : ↥(crossEdges G S Sᶜ)) : ↥(Sᶜ) := ⟨t.val.2,((cross_mem G).mp t.property).2.1⟩

def pairInCut (ne : p≠q) : Bool ↪ ↥(crossEdges G S Sᶜ) where
  toFun := fun | false => p | true => q
  inj' := by rintro (_|_) (_|_) eq <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim

theorem cut_pair_product (n₁ : p.val.1≠q.val.1) (n₂ : p.val.2≠q.val.2) :
    (univ.filter (PathSet (ends (sideGraph G S)) (inShore G S p) (inShore G S q))).card *
    (univ.filter (PathSet (ends (sideGraph G Sᶜ)) (outShore G S p) (outShore G S q))).card ≤
    (cyclePairs (ends G) (crossingLabel G S p) (crossingLabel G S q)).card := by
  let lj := ends (sideGraph G S)
  let rj := ends (sideGraph G Sᶜ)
  let a := inShore G S p
  let b := inShore G S q
  let x := outShore G S p
  let y := outShore G S q
  let sel := pairInCut G S p q (fun eq => n₁ (congrArg (fun t => t.val.1) eq))
  let i := ((Function.Embedding.refl _).sumMap sel).trans (cutEquiv G S).toEmbedding
  have correct (z) : SameEnds (onEnds (shoreVertex S) (joinedPaths lj rj a b x y z)) (ends G (i z)) := by
    apply Sym2.mk_eq_mk_iff.mp
    apply Eq.trans _ (i z).val.out_eq.symm
    rcases z with (k|k)|(_|_)
    · exact congrArg (Sym2.map (Subtype.val : ↥S → V)) k.val.out_eq
    · exact congrArg (Sym2.map (Subtype.val : ↥(Sᶜ) → V)) k.val.out_eq
    · rfl
    · rfl
  exact count_joined_paths lj rj a b x y (ends G) i (shoreVertex S)
    (fun h => n₁ (congrArg Subtype.val h)) (fun h => n₂ (congrArg Subtype.val h)) correct

theorem separated_pair_count (rigid : VertexConnectivity G 3) (few : (crossEdges G S Sᶜ).card≤3)
    (indep : disjointEdges G (crossingLabel G S p) (crossingLabel G S q)) :
    sizeRank G-1 ≤ (cyclePairs (ends G) (crossingLabel G S p) (crossingLabel G S q)).card := by
  have n₁ : p.val.1≠q.val.1 := by
    intro eq
    exact indep _ (Sym2.mem_mk_left ..) (eq ▸ Sym2.mem_mk_left ..)
  have n₂ : p.val.2≠q.val.2 := by
    intro eq
    exact indep _ (Sym2.mem_mk_right ..) (eq ▸ Sym2.mem_mk_right ..)
  have enough (T : Finset V) (x y : ↥T) (ne : x≠y) : 2≤T.card := by
    have two := Fintype.one_lt_card_iff.mpr ⟨x,y,ne⟩
    rw [Fintype.card_coe] at two;omega
  have lowerL := enough S (inShore G S p) (inShore G S q) (fun h => n₁ (congrArg Subtype.val h))
  have lowerR := enough Sᶜ (outShore G S p) (outShore G S q) (fun h => n₂ (congrArg Subtype.val h))
  have L := shore_two_connected G rigid S lowerL lowerR few
  have R := shore_two_connected G rigid Sᶜ lowerR (by simpa using lowerL)
    (by simpa only [compl_compl,cross_card] using few)
  have pl := simple_paths_lower (sideGraph G S) L (u := inShore G S p) (v := inShore G S q)
    (fun h => n₁ (congrArg Subtype.val h))
  have pr := simple_paths_lower (sideGraph G Sᶜ) R (u := outShore G S p) (v := outShore G S q)
    (fun h => n₂ (congrArg Subtype.val h))
  have cnt := (Nat.mul_le_mul pl pr).trans (cut_pair_product G S p q n₁ n₂)
  have exactEdges := Fintype.card_congr (cutEquiv G S)
  simp only [Fintype.card_sum,Fintype.card_coe,← SimpleGraph.edgeFinset_card] at exactEdges
  have vertices := card_add_card_compl S
  let b := sizeRank (sideGraph G S)
  let c := sizeRank (sideGraph G Sᶜ)
  have le : sizeRank G ≤ b+c+2 := by
    change (sideGraph G S).edgeFinset.card + (sideGraph G Sᶜ).edgeFinset.card + (crossEdges G S Sᶜ).card = G.edgeFinset.card at exactEdges
    dsimp [b,c,sizeRank]
    change _ ≤ ((sideGraph G S).edgeFinset.card+1-Fintype.card ↥S)+((sideGraph G Sᶜ).edgeFinset.card+1-Fintype.card ↥(Sᶜ))+2
    rw [Fintype.card_coe,Fintype.card_coe]
    omega
  change (b+1)*(c+1) ≤ _ at cnt
  have k : b+c+1 ≤ (b+1)*(c+1) := by nlinarith only [Nat.zero_le (b*c)]
  exact (show sizeRank G-1≤b+c+1 by omega).trans (k.trans cnt)

end DistinctCycleLengths.RigidApex
