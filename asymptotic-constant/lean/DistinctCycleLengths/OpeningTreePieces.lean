module
public import DistinctCycleLengths.OpeningPacketUnion
public import DistinctCycleLengths.OpeningRetainedPacket

/-! Joining the retained tree to the finite openings of its heavy
stations. Each heavy station has a separate rank roster. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.TreePieces
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees NetworkBudget
open scoped Classical
variable {m n K U : ℕ} {G : Edges m n} (t : EmbeddedTree G)
variable {r q : Fin t.row.stationCount→RankList} {A : ℝ}
variable (O : ∀i,GraphOpening (networkGraph (t.net i)) (r i) (q i) K U A)

def roster (r : Fin t.row.stationCount→RankList) : Option (Fin t.row.stationCount) → RankList
  | none => t.stations
  | some i => r i

def branch (i : Fin t.row.stationCount) : RowPacket G (r i) K :=
  if i∈t.light K then RowPacket.empty G (r i) K else (O i).packet.push (t.networkInto i)

def parts : (j : Option (Fin t.row.stationCount)) → RowPacket G (roster t r j) K
  | none => (t.lightPacket K).packet
  | some i => branch t O i

theorem branch_source (i : Fin t.row.stationCount) : ∀ a : (branch t O i).output.Label,
    ∀ x∈(branch t O i).output.group a.1 a.2,i∉t.light K ∧ ∃ b,(t.networkInto i).edge b=x := by
  let good (P : RowPacket G (r i) K) := ∀ a : P.output.Label,∀ x∈P.output.group a.1 a.2,
    i∉t.light K ∧ ∃ b,(t.networkInto i).edge b=x
  change good (branch t O i)
  by_cases h : i∈t.light K
  · simp only [branch,h,ite_true]
    intro a; exact Fin.elim0 a.1
  · simp only [branch,h,ite_false]
    intro a x hx
    obtain ⟨b,_,eq⟩ := mem_map.mp hx
    exact ⟨h,b,eq⟩

theorem separate : PacketUnion.Apart (parts t O) := by
  have lr (i : Fin t.row.stationCount) (a : (t.lightPacket K).packet.output.Label)
      (b : (branch t O i).output.Label) :
      Disjoint ((t.lightPacket K).packet.output.group a.1 a.2) ((branch t O i).output.group b.1 b.2) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hi,z,eq⟩ := branch_source t O i b x hy
    exact (t.lightPacket K).avoids a x hx i hi z eq.symm
  rintro (_|i) (_|j) ne a b
  · exact (ne rfl).elim
  · exact lr j a b
  · exact (lr i b a).symm
  · apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨_,e,eq⟩ := branch_source t O i a x hi
    obtain ⟨_,f,ef⟩ := branch_source t O j b x hj
    exact t.networks_separate i j (fun h => ne (congrArg some h)) e f (eq.trans ef.symm)

def packet := PacketUnion.packet (parts t O) (separate t O)

theorem total_rank : (packet t O).output.rowRank =
    (t.lightPacket K).packet.output.rowRank + ∑ i∈univ\t.light K,(O i).output.rowRank := by
  have h := PacketUnion.complete_rank (parts t O) (separate t O)
  rw [Fintype.sum_option] at h
  refine h.trans (congrArg (_+·) ?_)
  have eq : univ\t.light K=univ.filter (fun i => i∉t.light K) := by ext; simp
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases used : i∈t.light K
  · simp [parts,branch,used]
  · simp only [parts,branch,used,ite_false,not_false_eq_true,ite_true]
    rfl

end DistinctCycleLengths.Structure.TreePieces
end
