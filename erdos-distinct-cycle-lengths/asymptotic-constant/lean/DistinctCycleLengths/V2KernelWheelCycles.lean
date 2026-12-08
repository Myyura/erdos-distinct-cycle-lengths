module
public import DistinctCycleLengths.V2KernelClique

/-! The actual clockwise arcs, spoke pairs and rim cycle of a wheel.
Vertices on the rim are residues modulo n. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Wheel
open Finset Mesh.EarCount Mesh.Subdivision RigidApex
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def graph (n : ℕ) : ZMod n ⊕ ZMod n → Option (ZMod n) × Option (ZMod n)
  | .inl a => (some a,some (a+1))
  | .inr a => (none,some a)

def template (k : ℕ) : Fin k ⊕ Bool → Option (Fin (k+1)) × Option (Fin (k+1))
  | .inl i => (some i.castSucc,some i.succ)
  | .inr false => (none,some 0)
  | .inr true => (some (Fin.last k),none)

theorem template_cycle (k : ℕ) : Cycle (template k) univ := by
  constructor
  · refine ⟨⟨.inr false,mem_univ _⟩,?_⟩
    intro c agree
    have zero : c none=c (some 0) := agree (.inr false) (mem_univ _)
    have reach (i : Fin (k+1)) : c (some i)=c none := by
      induction i using Fin.induction with
      | zero => exact zero.symm
      | succ j ih => exact (agree (.inl j) (mem_univ _)).symm.trans ih
    have all (i : Option (Fin (k+1))) : c i=c none := by cases i; rfl; apply reach
    intro e _ f _
    exact (all _).trans (all _).symm
  · rintro (_|j)
    · right; simp [degree,Fintype.sum_sum_type,template]
    · right
      let F (z : Fin (k+1)) := if z=j then 1 else 0
      have total : ∑ z,F z = 1 := by simp [F]
      have first := (Fin.sum_univ_castSucc F).symm.trans total
      have last := (Fin.sum_univ_succ F).symm.trans total
      simp only [degree,Fintype.sum_sum_type,template,Option.some.injEq,reduceCtorEq,ite_false,
        Fintype.sum_bool,sum_add_distrib,add_zero,zero_add]
      dsimp [F] at first last
      omega

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem inject_offset {k : ℕ} (le : k≤n) (a : ZMod n) :
    Function.Injective (fun i : Fin k => a+(i.val:ZMod n)) := by
  intro i j eq
  have e := (ZMod.natCast_eq_natCast_iff' ..).mp (add_left_cancel eq)
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le le),Nat.mod_eq_of_lt (j.isLt.trans_le le)] at e
  exact Fin.ext e

def interval (k : ℕ) (lt : k<n) (a : ZMod n) : Finset (ZMod n) :=
  univ.map ⟨fun i : Fin k => a+(i.val:ZMod n),inject_offset lt.le a⟩

omit [NeZero n] in
theorem interval_mem {k : ℕ} (lt : k<n) (a x : ZMod n) :
    x∈interval k lt a ↔ ∃ i : Fin k,a+(i.val:ZMod n)=x := by simp [interval]

omit [NeZero n] in
theorem endpoint_apart {k : ℕ} (pos : 0<k) (lt : k<n) (a : ZMod n) :
    a ≠ a+(k:ZMod n) := by
  intro eq
  have j : (0:ZMod n)=(k:ZMod n) := add_left_cancel ((add_zero a).trans eq)
  have h := (ZMod.natCast_eq_natCast_iff' 0 k n).mp (by simpa using j)
  simp [Nat.mod_eq_of_lt lt] at h
  omega

omit [NeZero n] in
theorem end_off {k : ℕ} (lt : k<n) (a : ZMod n) : a+(k:ZMod n) ∉ interval k lt a := by
  intro h
  obtain ⟨i,e⟩ := (interval_mem lt ..).mp h
  have num := (ZMod.natCast_eq_natCast_iff' ..).mp (add_left_cancel e)
  rw [Nat.mod_eq_of_lt (i.isLt.trans lt),Nat.mod_eq_of_lt lt] at num
  exact (Nat.ne_of_lt i.isLt) num

def arc {k : ℕ} (lt : k<n) (a : ZMod n) := (interval k lt a).disjSum {a,a+(k:ZMod n)}
def rim (n : ℕ) [NeZero n] : Finset (ZMod n ⊕ ZMod n) := univ.disjSum ∅

theorem arc_cycle {k : ℕ} (pos : 0<k) (lt : k<n) (a : ZMod n) : Circuit (graph n) (arc lt a) := by
  let base : Fin k ↪ ZMod n := ⟨fun i => a+(i.val:ZMod n),inject_offset lt.le a⟩
  let vertices : Fin (k+1) ↪ ZMod n := ⟨fun i => a+(i.val:ZMod n),inject_offset lt a⟩
  let ports : Bool ↪ ZMod n := ⟨fun b => if b then a+(k:ZMod n) else a,by
    rintro (_|_) (_|_) e <;> first | rfl | exact (endpoint_apart pos lt a e).elim | exact (endpoint_apart pos lt a e.symm).elim⟩
  let edges := base.sumMap ports
  have image : (univ : Finset (Fin k ⊕ Bool)).map edges=arc lt a := by
    ext e
    rcases e with j|j
    · simp [edges,base,interval,arc]
    · simp [edges,ports,arc,Bool.exists_bool,eq_comm]
  rw [←image]
  apply (abstract_circuit_iff ..).mpr
  apply cycle_embedding _ _ edges vertices.optionMap _ (template_cycle k)
  rintro (i|(_|_))
  · left
    simp [template,graph,edges,base,vertices,TwoTrees.onEnds,add_assoc]
  · left
    simp [template,graph,edges,ports,vertices,TwoTrees.onEnds]
  · right
    simp [template,graph,edges,ports,vertices,TwoTrees.onEnds]

theorem rim_cycle : Circuit (graph n) (rim n) := by
  let R (e : ZMod n) := (e,e+1)
  have simple : Cycle R univ := by
    constructor
    · refine ⟨⟨0,mem_univ _⟩,?_⟩
      intro c eq
      have reach (i : ℕ) : c (i:ZMod n)=c 0 := by
        induction i with
        | zero => simp
        | succ i ih => rw [Nat.cast_succ]; exact (eq (i:ZMod n) (mem_univ _)).symm.trans ih
      intro e _ f _
      simpa [R] using (reach e.val).trans (reach f.val).symm
    · intro v
      right
      have second : (∑ i : ZMod n,if i+1=v then 1 else 0)=1 := by
        have h (i : ZMod n) : i+1=v ↔ i=v-1 := eq_sub_iff_add_eq.symm
        simp_rw [h];simp
      simp [degree,R,sum_add_distrib,second]
  have lift := cycle_embedding R (graph n) Function.Embedding.inl Function.Embedding.some
    (fun _ => Or.inl rfl) simple
  apply (abstract_circuit_iff ..).mpr
  have eq : (univ : Finset (ZMod n)).map Function.Embedding.inl = rim n := by ext (a|a) <;> simp [rim]
  rw [←eq];exact lift

end
end DistinctCycleLengths.V2.TwoState.Hull.Wheel
