module
public import DistinctCycleLengths.StructureSeriesParallelTransfer

/-! The child parities along a series skeleton all equal the parity at
the parent poles. Inside a selected simple path its only flows are the
empty set and the entire path. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount Stations
open scoped Classical
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
variable {g : I→X×X} {u v : X}

theorem flow_in_path (uv : u≠v) {R : Finset I} (path : PathSet g u v R) {s : Finset I}
    (sub : s⊆R) {p : ZMod 2} (f : Flow g u v s p) : (p=0 ∧ s=∅) ∨ (p=1 ∧ s=R) := by
  obtain ⟨bound,free⟩ := path_parity g uv path
  have ph : p=0 ∨ p=1 := (show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) p
  rcases ph with rfl|rfl
  · exact Or.inl ⟨rfl,free _ sub (by simpa [Flow,Circulation] using f)⟩
  · right
    refine ⟨rfl,Subset.antisymm sub ?_⟩
    apply sdiff_eq_empty_iff_subset.mp
    apply free _ (sdiff_subset ..)
    intro c
    have sum : moment g (R\s) c+moment g s c=moment g R c := by
      simp only [moment,←sum_union sdiff_disjoint,sdiff_union_of_subset sub]
    rw [bound,show moment g s c=c u+c v from by simpa using f c] at sum
    exact add_eq_right.mp sum

variable {B W : I→Type*} [∀i,Fintype (B i)]
theorem series_flow (N : (i:I)→B i→External (W i)×External (W i)) (uv : u≠v)
    (path : PathSet g u v univ) (s : Finset (Private B)) (p : ZMod 2) :
    Flow (expand g N) (.inl u) (.inl v) s p ↔
    ∀ i,Flow (N i) (.inl false) (.inl true) (privateFiber s i) p := by
  constructor
  · intro source
    obtain ⟨child,spine⟩ := (expansion_flow_iff g N u v s p).mp source
    let w := coefficient N s
    let active := univ.filter (fun i => w i=1)
    have h : Flow g u v active p := by
      intro c
      rw [←spine c]
      simp only [active,moment,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      change (if w i=1 then _ else 0)=w i*_
      rcases (show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) (w i) with h|h <;> simp [h]
    have all (i) : w i=p := by
      rcases flow_in_path uv path (subset_univ active) h with ⟨rfl,emp⟩|⟨rfl,full⟩
      · apply (or_iff_left ?_).mp ((show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) (w i))
        intro hi
        have mem : i∈active := mem_filter.mpr ⟨mem_univ _,hi⟩
        exact notMem_empty _ (emp ▸ mem)
      · have hi : i∈active := full.symm ▸ mem_univ i
        exact (mem_filter.mp hi).2
    intro i
    exact all i ▸ child i
  · intro child
    apply expansion_flow_of g N u v s p (fun _ => p) child
    intro c
    rw [←mul_sum]
    exact congrArg (p*·) ((path_parity g uv path).1 c)

end DistinctCycleLengths.Structure
