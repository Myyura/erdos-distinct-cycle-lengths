module
public import DistinctCycleLengths.StructureTwoSumNetworks

/-! Two-edge-sum data keep precisely two common vertices. The SPQR cuts
have additional strict size decreases. A pair of parallel edges can use
the same gluing formula even when one shore has no internal vertex. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset Structure
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
structure PhysicalSplit (G : E → V × V) where
  left : Part G
  right : Part G
  a : V
  b : V
  distinct : a ≠ b
  shared : left.verts ∩ right.verts = {a,b}
  cover : left.verts ∪ right.verts = univ
  edgeCover : left.edges ∪ right.edges = univ
  disjoint : Disjoint left.edges right.edges

variable {G : E → V × V}
def PhysicalSplit.ofTwoSplit (d : TwoSplit G) : PhysicalSplit G :=
  ⟨d.left,d.right,d.a,d.b,d.distinct,d.shared,d.cover,d.edgeCover,d.disjoint⟩

namespace PhysicalSplit
variable (D : PhysicalSplit G)
def flip : PhysicalSplit G :=
  ⟨D.right,D.left,D.a,D.b,D.distinct,(inter_comm ..).trans D.shared,(union_comm ..).trans D.cover,
    (union_comm ..).trans D.edgeCover,D.disjoint.symm⟩

def port₁ : ↥D.left.verts := ⟨D.a,(mem_inter.mp (D.shared ▸ mem_insert_self ..)).1⟩
def port₂ : ↥D.left.verts := ⟨D.b,(mem_inter.mp (D.shared ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩

def leftEnds := augment D.left D.port₁ D.port₂
def rightEnds := D.flip.leftEnds

theorem euler_rank :
    ((Fintype.card (Option ↥D.left.edges) : ℤ) - Fintype.card ↥D.left.verts + 1) +
    ((Fintype.card (Option ↥D.right.edges) : ℤ) - Fintype.card ↥D.right.verts + 1) =
    ((Fintype.card E : ℤ) - Fintype.card V + 1) + 1 := by
  have es := card_union_of_disjoint D.disjoint
  rw [D.edgeCover,card_univ] at es
  have vs := card_union_add_card_inter D.left.verts D.right.verts
  rw [D.cover,D.shared,card_univ,card_pair D.distinct] at vs
  simp only [Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one]
  omega

end PhysicalSplit
end
end DistinctCycleLengths.V2
