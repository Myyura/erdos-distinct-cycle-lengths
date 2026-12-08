module
public import DistinctCycleLengths.V2ElementaryPayment

/-! Parallel edges are peeled off in pairs. The augmented two-vertex shore
is exactly the three-road graph, and the other augmented shore has one
fewer edge and the same number of vertices as the input. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset Structure RigidApex Mesh.Subdivision TwoState
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {g : E → V × V} (D : PhysicalSplit g)

namespace PhysicalSplit
theorem children (hg : BiconnectedOn g univ univ) :
    BiconnectedOn D.leftEnds univ univ ∧ BiconnectedOn D.rightEnds univ univ := by
  have ab : D.a ∈ D.left.verts ∩ D.right.verts := D.shared ▸ mem_insert_self ..
  have bb : D.b ∈ D.left.verts ∩ D.right.verts := D.shared ▸ mem_insert_of_mem (mem_singleton_self _)
  constructor
  · exact augmented_side _ _ D.distinct ab bb D.shared.subset (by rwa [D.edgeCover,D.cover])
  · exact augmented_side _ _ D.distinct (mem_inter.mpr (mem_inter.mp ab).symm) (mem_inter.mpr (mem_inter.mp bb).symm)
      (by rw [inter_comm,D.shared]) (by rwa [union_comm D.right.edges,union_comm D.right.verts,D.edgeCover,D.cover])

theorem left_loopless (no : ∀ e,(g e).1 ≠ (g e).2) : ∀ e,(D.leftEnds e).1≠(D.leftEnds e).2 := by
  rintro (_|e) eq
  · exact D.distinct (congrArg Subtype.val eq)
  · exact no e.val (congrArg Subtype.val eq)

theorem right_loopless (no : ∀ e,(g e).1 ≠ (g e).2) : ∀ e,(D.rightEnds e).1≠(D.rightEnds e).2 :=
  D.flip.left_loopless no

variable (a b : E) (diff : a≠b) (nl : (g a).1≠(g a).2) (same : SameEnds (g b) (g a))

include diff in
def parallel : PhysicalSplit g where
  a := (g a).1
  b := (g a).2
  distinct := nl
  left := ⟨({a,b}:Finset E)ᶜ,univ,fun _ _ => ⟨mem_univ _,mem_univ _⟩⟩
  right := ⟨{a,b},{(g a).1,(g a).2},by
    intro e he
    rcases mem_insert.mp he with rfl|h
    · simp
    · obtain rfl := mem_singleton.mp h
      rcases same with eq|eq <;> simp [eq]⟩
  shared := by simp
  cover := by simp
  edgeCover := by ext e; simp only [mem_union,mem_compl,mem_univ,iff_true]; exact Classical.or_iff_not_imp_left.mpr (fun h => Classical.not_not.mp h)
  disjoint := disjoint_compl_left

theorem parallel_sizes :
    let T := parallel a b diff nl same
    Fintype.card ↥T.left.verts=Fintype.card V ∧
    Fintype.card (Option ↥T.left.edges)+1=Fintype.card E ∧
    Fintype.card ↥T.right.verts=2 ∧ Fintype.card (Option ↥T.right.edges)=3 := by
  have eq := card_add_card_compl ({a,b} : Finset E)
  rw [card_pair diff] at eq
  simp only [parallel,Fintype.card_coe,Fintype.card_option,card_univ,card_pair diff,card_pair nl]
  exact ⟨trivial,(by rw [←eq]; omega),trivial,trivial⟩

end PhysicalSplit
end
end DistinctCycleLengths.V2
