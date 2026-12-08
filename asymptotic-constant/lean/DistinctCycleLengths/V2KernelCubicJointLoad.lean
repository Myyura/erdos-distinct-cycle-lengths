module
public import DistinctCycleLengths.V2KernelCubicArms

/-! On deleting a cubic edge each surviving cycle visiting an endpoint
uses both remaining arms. A nonzero character on a pair of opposite
arms therefore bounds the joint endpoint mass by one half. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.LongRim
open Finset Mesh Mesh.Subdivision Mesh.EarCount Deletion
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n)

theorem cubic_visit_arm {d f : Fin m} (ne : f≠d) (z : Fin n) (deg : valence G z=3)
    (old : incidence G d z=1) (arm : incidence G f z=1) (c : Actual G) (off : d∉c.val) :
    visits G c z = if f∈c.val then 1 else 0 := by
  have non (e) : 0 ≤ incidence G e z := by unfold incidence;split <;> split <;> norm_num
  have values := visits_binary G c z
  by_cases hit : f∈c.val
  · have ge := single_le_sum (f:=fun e => incidence G e z) (fun e _ => non e) hit
    rw [arm] at ge
    rw [ite_eq_left hit]
    rcases values with zero|one
    · unfold visits at zero;linarith
    · exact one
  · have pair : ({f,d} : Finset (Fin m))⊆c.valᶜ := by
      intro e h
      rcases mem_insert.mp h with rfl|q
      · exact mem_compl.mpr hit
      · exact (mem_singleton.mp q) ▸ mem_compl.mpr off
    have ge := sum_le_sum_of_subset_of_nonneg (f:=fun e => incidence G e z) pair (fun i _ _ => non i)
    simp only [sum_pair ne,old,arm] at ge
    have all := sum_add_sum_compl c.val (fun e => incidence G e z)
    change _=valence G z at all
    rw [deg] at all
    rw [ite_eq_right hit]
    rcases values with zero|one
    · exact zero
    · unfold visits at one;linarith

def ChildCharacters (v : ∀ d,Child G d → ℝ) : Prop :=
  ∀ d (χ : Finset (Survives d) → ZMod 2), Character (erased G d) χ →
    NontrivialCharacter (erased G d) χ → 1≤∑ t : Child G d,if χ t.val≠0 then v d t else 0

theorem arm_pair_bound (v : ∀ d,Child G d → ℝ) (d : Fin m) (f g : Survives d)
    (unit : ∀ e : Survives d,(∑ t,if e∈t.val then v d t else 0)=1) (odd : ChildCharacters G v)
    (sep : ∃ S : Finset (Survives d),Circulation (erased G d) S ∧ f∈S ∧ g∉S) :
    (∑ t : Child G d,if f∈t.val ∧ g∈t.val then v d t else 0)≤1/2 := by
  let χ (S : Finset (Survives d)) := chi S f+chi S g
  have add : Character (erased G d) χ := by
    intro S T _ _
    simp only [χ,global_coordinate _ S T]
    abel
  obtain ⟨S,even,hf,hg⟩ := sep
  have lower := odd d χ add ⟨S,even,by simp [χ,chi,hf,hg]⟩
  have localId (t : Child G d) :
      (if χ t.val≠0 then v d t else 0) + 2*(if f∈t.val ∧ g∈t.val then v d t else 0)=
      (if f∈t.val then v d t else 0)+(if g∈t.val then v d t else 0) := by
    have two : (1:ZMod 2)+1=0 := by decide
    by_cases hf : f∈t.val <;> by_cases hg : g∈t.val <;> simp [χ,chi,hf,hg,two]
    ring
  have entire := sum_congr (s₁:=univ) rfl fun t _ => localId t
  simp only [sum_add_distrib,←mul_sum,unit] at entire
  linarith

theorem cubic_joint_at (v : ∀ d,Child G d → ℝ) (d : Fin m) (f g : Survives d)
    (unit : ∀ e : Survives d,(∑ t,if e∈t.val then v d t else 0)=1) (odd : ChildCharacters G v)
    (sep : ∃ S : Finset (Survives d),Circulation (erased G d) S ∧ f∈S ∧ g∉S)
    (cx : valence G (G d).1=3) (cy : valence G (G d).2=3) (noLoop : ∀ e,(G e).1≠(G e).2)
    (fx : incidence G f.val (G d).1=1) (gy : incidence G g.val (G d).2=1) :
    (∑ c,extend G d (v d) c*visits G c (G d).1*visits G c (G d).2)≤1/2 := by
  have left : incidence G d (G d).1=1 := by simp [incidence,Ne.symm (noLoop d)]
  have right : incidence G d (G d).2=1 := by simp [incidence,noLoop d]
  have eq := total G d (v d) (fun c x => x*visits G c (G d).1*visits G c (G d).2) (by simp)
  rw [eq]
  apply le_trans _ (arm_pair_bound G v d f g unit odd sep)
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  let c := (map G d t).val
  have off := (map G d t).property
  have mem (h : Survives d) : h.val∈c.val ↔ h∈t.val := mem_map' (f:=Function.Embedding.subtype _) (a:=h)
  rw [cubic_visit_arm G f.property _ cx left fx c off,cubic_visit_arm G g.property _ cy right gy c off]
  by_cases h : f∈t.val <;> by_cases k : g∈t.val <;> simp [mem f,mem g,h,k]

end
end DistinctCycleLengths.V2.TwoState.Hull.LongRim
