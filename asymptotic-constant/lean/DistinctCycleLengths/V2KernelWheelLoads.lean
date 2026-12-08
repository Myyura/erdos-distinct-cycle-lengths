module
public import DistinctCycleLengths.V2KernelWheelCycles

/-! Counts of true rim and spoke incidences in all translates of one arc. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Wheel
open Finset Mesh.EarCount
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n]

theorem interval_count {k : ℕ} (lt : k<n) (x : ZMod n) :
    (univ.filter (fun a : ZMod n => x∈interval k lt a)).card=k := by
  let f (i : Fin k) := x-(i.val:ZMod n)
  have inj : Function.Injective f := by
    intro i j eq
    have e : (i.val:ZMod n) = j.val := sub_right_injective eq
    exact Fin.ext (by have z := (ZMod.natCast_eq_natCast_iff' ..).mp e;simpa
      [Nat.mod_eq_of_lt (i.isLt.trans lt),Nat.mod_eq_of_lt (j.isLt.trans lt)] using z)
  have img : univ.filter (fun a : ZMod n => x∈interval k lt a) = univ.map ⟨f,inj⟩ := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_map,Function.Embedding.coeFn_mk,interval_mem,f]
    constructor
    · rintro ⟨i,h⟩;exact ⟨i,(eq_sub_iff_add_eq.mpr h).symm⟩
    · rintro ⟨i,h⟩;exact ⟨i,eq_sub_iff_add_eq.mp h.symm⟩
  rw [img,card_map,card_univ,Fintype.card_fin]

theorem rim_load {k : ℕ} (lt : k<n) (w : ℝ) (x : ZMod n) :
    (∑ a : ZMod n, if Sum.inl x∈arc lt a then w else 0)=k*w := by
  simp only [arc,inl_mem_disjSum,←sum_filter,sum_const,nsmul_eq_mul,interval_count]

theorem spoke_load {k : ℕ} (pos : 0<k) (lt : k<n) (w : ℝ) (x : ZMod n) :
    (∑ a : ZMod n, if Sum.inr x∈arc lt a then w else 0)=2*w := by
  have ne : x≠x-(k:ZMod n) := fun eq => (endpoint_apart pos lt x) (eq_sub_iff_add_eq.mp eq).symm
  have filter : univ.filter (fun a : ZMod n => Sum.inr x∈arc lt a)={x,x-k} := by
    ext a
    simp only [mem_filter,mem_univ,true_and,arc,inr_mem_disjSum,mem_insert,mem_singleton]
    rw [eq_sub_iff_add_eq];tauto
  rw [←sum_filter,filter,sum_const,card_pair ne]; simp [nsmul_eq_mul]

def edges {N : ℕ} (lt : N<n) : Option (Fin N × ZMod n) → Finset (ZMod n ⊕ ZMod n)
  | none => rim n
  | some (i,a) => arc (k:=i.val+1) (lt_of_le_of_lt i.isLt lt) a

theorem unique_edges {N : ℕ} (lt : N<n) : Function.Injective (edges lt) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) eq
  · rfl
  · have h := congrArg toRight eq
    simp only [edges,rim,arc,toRight_disjSum] at h
    exact False.elim (notMem_empty b (h.symm ▸ mem_insert_self _ _))
  · have h := congrArg toRight eq
    simp only [edges,rim,arc,toRight_disjSum] at h
    simp at h
  · have left := congrArg toLeft eq
    have size := congrArg card left
    simp only [edges,arc,toLeft_disjSum,interval,card_map,card_univ,Fintype.card_fin] at size
    obtain rfl : i=j := Fin.ext (by omega)
    have endEq := congrArg toRight eq
    simp only [edges,arc,toRight_disjSum] at endEq
    simp only [edges,arc,toLeft_disjSum] at left
    have first : b∈({a,a+((i.val+1:ℕ):ZMod n)}:Finset (ZMod n)) := endEq ▸ mem_insert_self ..
    rcases mem_insert.mp first with same|endAt
    · rw [same]
    · have member : b∈interval (i.val+1) (lt_of_le_of_lt i.isLt lt) b := by
        apply (interval_mem ..).mpr
        exact ⟨0,by simp⟩
      exact (end_off (lt_of_le_of_lt i.isLt lt) a ((mem_singleton.mp endAt) ▸ (left.symm ▸ member))).elim

end
end DistinctCycleLengths.V2.TwoState.Hull.Wheel
