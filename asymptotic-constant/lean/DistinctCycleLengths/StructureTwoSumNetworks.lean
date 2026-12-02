module
public import DistinctCycleLengths.StructureSumTree
public import DistinctCycleLengths.NetworkTerminalRank

/-! At every actual two-sum split the two unaugmented sides are connected
networks. Their terminal path counts dominate their ranks plus one. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex Mesh.Subdivision
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] {G : E → V × V}

namespace TwoSplit
variable (D : TwoSplit G)
def flip : TwoSplit G where
  left := D.right
  right := D.left
  a := D.a
  b := D.b
  distinct := D.distinct
  shared := (inter_comm ..).trans D.shared
  cover := (union_comm ..).trans D.cover
  edgeCover := (union_comm ..).trans D.edgeCover
  disjoint := D.disjoint.symm
  leftSmall := D.rightSmall
  rightSmall := D.leftSmall

def port₁ : ↥D.left.verts := ⟨D.a,(mem_inter.mp (D.shared ▸ mem_insert_self ..)).1⟩
def port₂ : ↥D.left.verts := ⟨D.b,(mem_inter.mp (D.shared ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩

theorem left_whole (hg : BiconnectedOn G univ univ) : Whole D.left.ends := by
  classical
  obtain ⟨bico,_⟩ := D.children hg
  have full : Whole D.leftEnds := by simpa [BiconnectedOn,Whole,alive] using bico none
  have cuts (z : ↥D.left.verts) : VertexConnected D.leftEnds (· ≠ z) (fun _ => True) := by
    simpa [alive] using bico (some z)
  have third : ∃ x : ↥D.left.verts, x ≠ (D.leftEnds none).1 ∧ x ≠ (D.leftEnds none).2 := by
    obtain ⟨x,_,miss⟩ := exists_mem_notMem_of_card_lt_card (s := D.right.verts) (t := univ)
      (by simpa only [card_univ] using D.rightSmall)
    have mx : x ∈ D.left.verts ∪ D.right.verts := D.cover ▸ mem_univ _
    have inL := (mem_union.mp mx).resolve_right miss
    have a : D.a ∈ D.right.verts := (mem_inter.mp (D.shared ▸ mem_insert_self ..)).2
    have b : D.b ∈ D.right.verts := (mem_inter.mp (D.shared ▸ mem_insert_of_mem (mem_singleton_self _))).2
    refine ⟨⟨x,inL⟩,fun eq => miss ?_,fun eq => miss ?_⟩
    · have h : x = D.a := congrArg Subtype.val eq
      exact h ▸ a
    · have h : x = D.b := congrArg Subtype.val eq
      exact h ▸ b
  obtain ⟨point,agree⟩ := delete_edge D.leftEnds none full cuts third
  refine ⟨point,?_⟩
  intro c align
  apply agree c
  intro e he
  cases e with
  | none => contradiction
  | some e => exact align e trivial

theorem path_bound (hg : BiconnectedOn G univ univ) (nl : ∀ e,(G e).1 ≠ (G e).2) :
    ((D.left.edges.card+1-D.left.verts.card)+1 ≤ (allPaths D.left.ends D.port₁ D.port₂).card) ∧
    ((D.right.edges.card+1-D.right.verts.card)+1 ≤
      (allPaths D.right.ends D.flip.port₁ D.flip.port₂).card) := by
  have first (d : TwoSplit G) : (d.left.edges.card+1-d.left.verts.card)+1 ≤
      (allPaths d.left.ends d.port₁ d.port₂).card := by
    have ports : d.port₁ ≠ d.port₂ := fun eq => d.distinct (congrArg Subtype.val eq)
    have closure : markedClosure d.left.ends d.port₁ d.port₂ = d.leftEnds := by
      funext e; cases e <;> rfl
    simpa only [Fintype.card_coe] using network_terminal_count d.left.ends ports (d.left_whole hg)
      (fun e eq => nl e.val (congrArg Subtype.val eq)) (closure ▸ (d.children hg).1)
  exact ⟨first D,first D.flip⟩
end TwoSplit

end DistinctCycleLengths.Structure
