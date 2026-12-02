module
public import DistinctCycleLengths.StructureForestLayout

/-! Exact accounting of component ranks. Each filled forest component
loses one unit of credit when finalized. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {P : Type} {d n : ℕ} {G : Edges d n} {x y : Fin n} {D : MarkedRigid G x y}
variable {v : Fin D.F.n} {N : P→Network} {idx : Fin d→P} {K : ℕ}
namespace MarkedForest
variable (M : MarkedForest D v N idx K) (fallback : P)

theorem rank_sum :
    (∑ i∈M.detached,(N (idx i)).rank)+(∑ i : ↥M.light,(N (idx (M.spoke i))).rank)
      = ∑ i,(N (idx i)).rank := by
  let b (i : Fin d) := (N (idx i)).rank
  have attached : (∑ i : ↥M.light,b (M.spoke i))=∑ j∈M.attached,b j := by
    unfold MarkedForest.attached
    rw [sum_image (fun _ _ _ _ eq => M.spoke_injective eq)]
  have detached : (∑ j∈M.detached,b j)=∑ j∈(univ\M.attached),b j := by
    apply sum_subset_zero_on_sdiff
    · exact fun _ hj => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2⟩
    · intro j hj
      obtain ⟨hj,out⟩ := mem_sdiff.mp hj
      have no := (mem_sdiff.mp hj).2
      by_contra ne
      exact out (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero ne,no⟩)
    · exact fun _ _ => rfl
  change (∑ i∈M.detached,b i)+(∑ i : ↥M.light,b (M.spoke i))=∑ i,b i
  rw [attached,detached,sum_sdiff (subset_univ _)]

theorem total_credit :
    (∑ c : M.Rows fallback,(M.spine fallback c.val).credit N)=
      ∑ i : ↥M.light,((N (idx (M.spoke i))).rank+1) := by
  let e := Equiv.ofBijective (M.rowSite fallback) ⟨M.rowSite_inj fallback,M.rowSite_surj fallback⟩
  rw [←e.sum_comp (fun i => (N (idx (M.spoke i))).rank+1)]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro i _
  have eq := (M.owner_eq fallback c.val i).trans (congrArg idx (M.embedding_spoke fallback c.val i))
  exact congrArg (fun z => (N z).rank+1) eq

theorem recovery :
    (M.layout fallback).recovered+Fintype.card (M.Rows fallback) =
    (∑ j,(N (idx j)).rank)+M.light.card := by
  let S (c : M.Rows fallback) := (M.spine fallback c.val).credit N
  have pos (c : M.Rows fallback) : 0<S c := by
    let i := c.property.some
    exact lt_of_lt_of_le (show 0<(N ((M.spine fallback c.val).owner i)).rank+1 by omega)
      (single_le_sum (f:=fun j => (N ((M.spine fallback c.val).owner j)).rank+1) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have all : (∑ c,(S c-1))+Fintype.card (M.Rows fallback)=∑ c,S c := by
    calc
      _ = (∑ c : M.Rows fallback,(S c-1)) + ∑ _ : M.Rows fallback,1 := by simp
      _ = _ := by rw [←sum_add_distrib]; exact sum_congr rfl fun c _ => by have := pos c; omega
  have credits := M.total_credit fallback
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_coe,Nat.cast_id] at credits
  have total := M.rank_sum
  change (∑ c,(S c-1))+(∑ j∈M.detached,(N (idx j)).rank)+_=_
  change (∑ c,S c)=_ at credits
  omega

end MarkedForest
end DistinctCycleLengths.Structure
