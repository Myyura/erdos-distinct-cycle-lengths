module
public import DistinctCycleLengths.V2ThreeCutCycles

/-! Edge-by-edge transfer through a cubic cap. Every output row names a
genuine cycle and uses precisely the two input sets of retained edges. -/
@[expose] public section
namespace DistinctCycleLengths.V2.ThreeCut
open Finset Mesh.EarCount TwoState
open scoped Classical
noncomputable section

def ports : Option (Fin 3) → Finset (Fin 3)
  | none => ∅
  | some k => univ.erase k

theorem ports_nonempty (k : Fin 3) : (ports (some k)).Nonempty := by
  fin_cases k <;> decide

/-- A single state of a finite payment on the physical cap. Multiple rows
may belong to a cycle: both coordinates of a row can include its probability
mass. The label join is bilinear in these two weighted coordinates. -/
structure Rows {E V : Type} (g : E → V × V) (u : Fin 3 → V) where
  I : Option (Fin 3) → Type
  finite : ∀ k, Fintype (I k)
  inside : ∀ k, I k → Finset E
  valid : ∀ k i, Circuit (cap g u) ((inside k i).disjSum (ports k))
  label : ∀ k, I k → Label

attribute [instance] Rows.finite

namespace Rows
variable {E A V X : Type} {g : E → V × V} {h : A → X × X}
variable {u : Fin 3 → V} {v : Fin 3 → X}
variable (D : Rows g u) (F : Rows h v)

def marginal (k : Fin 3) := ∑ i, (D.label (some k) i).weight
def portLoad (p : Fin 3) := ∑ k : Fin 3, if p ≠ k then D.marginal k else 0
def innerLoad (e : E) := (∑ i, if e ∈ D.inside none i then (D.label none i).weight else 0) +
  ∑ k : Fin 3, ∑ i, if e ∈ D.inside (some k) i then (D.label (some k) i).weight else 0
def heights := (∑ i, (D.label none i).height) + ∑ k : Fin 3, ∑ i, (D.label (some k) i).height

theorem half (unit : ∀ p, D.portLoad p=1) (k : Fin 3) : D.marginal k=1/2 := by
  have a := unit 0
  have b := unit 1
  have c := unit 2
  norm_num [portLoad,Fin.sum_univ_succ] at a b c
  fin_cases k <;> dsimp <;> linarith

abbrev JoinedIndex := D.I none ⊕ (F.I none ⊕ ((k : Fin 3) × (D.I (some k) × F.I (some k))))

def edges : JoinedIndex D F → Finset ((E ⊕ A) ⊕ Fin 3)
  | .inl i => splice (D.inside none i) ∅ ∅
  | .inr (.inl j) => splice ∅ (F.inside none j) ∅
  | .inr (.inr ⟨k,i,j⟩) => splice (D.inside (some k) i) (F.inside (some k) j) (ports (some k))

def value : JoinedIndex D F → Label
  | .inl i => D.label none i
  | .inr (.inl j) => F.label none j
  | .inr (.inr ⟨k,i,j⟩) => join 2 (16/3) (D.label (some k) i) (F.label (some k) j)

theorem actual_circuit (j : JoinedIndex D F) : Circuit (joined g h u v) (edges D F j) := by
  rcases j with i|j|⟨k,i,j⟩
  · exact left_circuit g h u v _ (D.valid _ i)
  · exact right_circuit g h u v _ (F.valid _ j)
  · exact splice_circuit g h u v _ _ _ (ports_nonempty k) (D.valid _ i) (F.valid _ j)

def outputLoad (e : (E ⊕ A) ⊕ Fin 3) :=
  ∑ i : JoinedIndex D F, if e ∈ edges D F i then (value D F i).weight else 0

private theorem weighted_left {I J : Type*} [Fintype I] [Fintype J] (x : I → Label) (y : J → Label)
    (M : I → Prop) [DecidablePred M] (unit : ∑ j, (y j).weight = 1/2) :
    (∑ i, ∑ j, if M i then (join 2 (16/3) (x i) (y j)).weight else 0)
      = ∑ i, if M i then (x i).weight else 0 := by
  apply sum_congr rfl
  intro i _
  by_cases yes : M i
  · simp only [yes,ite_true,join,← mul_sum,unit]
    ring
  · simp [yes]

theorem left_load (ur : ∀ p, F.portLoad p=1) (e : E) :
    D.outputLoad F (.inl (.inl e)) = D.innerLoad e := by
  simp only [outputLoad,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    edges,splice,inl_mem_disjSum,notMem_empty,ite_false,sum_const_zero,zero_add,value,innerLoad]
  congr 1
  apply sum_congr rfl
  intro k _
  exact weighted_left _ _ _ (F.half ur k)

theorem right_load (ul : ∀ p, D.portLoad p=1) (e : A) :
    D.outputLoad F (.inl (.inr e)) = F.innerLoad e := by
  simp only [outputLoad,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    edges,splice,inl_mem_disjSum,inr_mem_disjSum,notMem_empty,ite_false,sum_const_zero,zero_add,value,innerLoad]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  convert weighted_left (F.label (some k)) (D.label (some k)) (fun j => e ∈ F.inside (some k) j) (D.half ul k) using 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [join,mul_comm,mul_left_comm,mul_assoc]

theorem cut_load (ul : ∀ p, D.portLoad p=1) (ur : ∀ p, F.portLoad p=1) (p : Fin 3) :
    D.outputLoad F (.inr p) = 1 := by
  simp only [outputLoad,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    edges,splice,inr_mem_disjSum,notMem_empty,ite_false,sum_const_zero,zero_add,value]
  rw [← ul p]
  apply sum_congr rfl
  intro k _
  by_cases use : p ≠ k
  · have yes : p ∈ ports (some k) := by simp [ports,use]
    simp only [yes,ite_true]
    rw [D.half ul k]
    simpa [use] using (three_cut_pair_budget univ univ (D.label (some k)) (F.label (some k)) (D.half ul k) (F.half ur k)).1
  · have eq : p=k := Classical.not_not.mp use
    subst k
    simp [ports]

theorem intercept (ul : ∀ p, D.portLoad p=1) (ur : ∀ p, F.portLoad p=1) :
    ∑ i : JoinedIndex D F, (value D F i).height = D.heights + F.heights - 4 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,value]
  have each (k : Fin 3) := (three_cut_pair_budget univ univ (D.label (some k))
    (F.label (some k)) (D.half ul k) (F.half ur k)).2
  simp_rw [each]
  simp only [heights,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Rows
end
end DistinctCycleLengths.V2.ThreeCut
