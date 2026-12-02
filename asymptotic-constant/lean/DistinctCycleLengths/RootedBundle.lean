module
public import DistinctCycleLengths.RootedParallel
public import DistinctCycleLengths.StructureParallelGroups

/-! In a terminal skeleton, collect all copies of each unmarked edge into
a parallel child. Copies of the parent edge form an outer parallel node
together with the parsed complement of their whole class. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I V J X : Type} [Fintype I] [Fintype V] [Fintype J] [Fintype X]
variable {g : I→V×V} {k : J→X×X} (D : Bundling g k)

def groupedClass (j : J) (ne : (k j).1≠(k j).2) : ParallelClass g where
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

variable {j : J} (ne : (k j).1≠(k j).2)
omit [Fintype V] [Fintype J] [Fintype X] in
theorem other_iff (i : I) : i∈(groupedClass D j ne).others ↔ D.tag i≠j := by
  simp [groupedClass,ParallelClass.others]

def restrictGroup : Bundling (groupedClass D j ne).rest (without k j) where
  tag i := ⟨D.tag i.val,(other_iff D ne i.val).mp i.property⟩
  onto i := by
    obtain ⟨a,ha⟩ := D.onto i.val
    exact ⟨⟨a,(other_iff D ne a).mpr (ha ▸ i.property)⟩,Subtype.ext ha⟩
  vert := D.vert
  ends i := D.ends i.val

variable {B W : I→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
variable (M : (i : I)→B i→External (W i)×External (W i))

def parsed_group (sub : ∀i,Parsed (M i) (.inl false) (.inl true)) (s : J) :
    Parsed (D.grouped M s) (.inl false) (.inl true) := by
  let T (a : D.Fiber s) := sub a.val
  have ends (i : D.Fiber s) : SameEnds (D.poles s i) ((.inl false:External PEmpty),.inl true) := by
    unfold Bundling.poles
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  let P := Presented.parallel ends
  let Z := P.parse T (by simp) (D.poles_whole s) (D.poles_differ s) (D.poles_closed s)
  exact Z.transport (composedIso D.poles (fun z => M (D.representation.edge z)) s) rfl rfl

include D in
theorem bundled_rule (nl : ∀i,(k i).1≠(k i).2)
    (connected : ∀j,Whole (without k j)) (bi : BiconnectedOn k univ univ)
    (shapes : ∀j,Nonempty (Presented (without k j) (k j).1 (k j).2)) : HoleRule g := by
  intro t _ B W _ _ M he hw sub
  let j := D.tag t
  let P := groupedClass D j (nl j)
  let Q := restrictGroup D (nl j)
  let m := fun (i : ↥P.others) => M i.val
  have tag (e : ↥P.others) : e.val≠t := fun eq => (other_iff D (nl j) _).mp e.property (congrArg D.tag eq)
  let T (i) := parsed_group Q m (fun a => (sub _ (tag a)).some) i
  let Z := (shapes j).some.parse T (nl j) (connected j) (fun i => nl i.val)
    ((withoutClosure k j).symm.bi bi)
  have r : Nonempty (ParallelRest P M) := ⟨Z.transport (Q.groupedIso m) rfl rfl⟩
  exact parallel_splice P M (by simp [P,groupedClass,j]) r he hw sub

end DistinctCycleLengths.NetworkBudget
end
