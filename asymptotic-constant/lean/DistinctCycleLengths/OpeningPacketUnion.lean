module
public import DistinctCycleLengths.OpeningRosterSum

/-! Combining edge-disjoint outputs on one source graph adds their
ranks and preserves the charge to each original occurrence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure
open Finset Mesh
open scoped Classical
variable {m n K : ℕ} {G : Edges m n} {I : Type} [Fintype I]
variable {r : I→RankList} (s : ∀i,RowPacket G (r i) K)
namespace PacketUnion
abbrev Rows := (i : I) × Fin (s i).output.rows
def row := (Fintype.equivFin (Rows s)).symm

def Apart := ∀ i j,i≠j → ∀ a : (s i).output.Label,∀ b : (s j).output.Label,
  Disjoint ((s i).output.group a.1 a.2) ((s j).output.group b.1 b.2)

def merge (sep : Apart s) : RowOpening G where
  rows := Fintype.card (Rows s)
  edges j := (s (row s j).1).output.edges (row s j).2
  verts j := (s (row s j).1).output.verts (row s j).2
  graph j := (s (row s j).1).output.graph (row s j).2
  decoration j := (s (row s j).1).output.decoration (row s j).2
  connected j := (s (row s j).1).output.connected (row s j).2
  group j := (s (row s j).1).output.group (row s j).2
  nonempty j := (s (row s j).1).output.nonempty (row s j).2
  cycles j := (s (row s j).1).output.cycles (row s j).2
  separate := by
    let label := (Equiv.sigmaCongrLeft (β:=fun z : Rows s => Fin ((s z.1).output.edges z.2)) (row s)).trans
      (Equiv.sigmaAssoc (fun i j => Fin ((s i).output.edges j)))
    intro a b ne
    let x := label a
    let y := label b
    change Disjoint ((s x.1).output.group x.2.1 x.2.2) ((s y.1).output.group y.2.1 y.2.2)
    have diff : x≠y := label.injective.ne ne
    rcases x with ⟨i,a⟩
    rcases y with ⟨j,b⟩
    by_cases eq : i=j
    · subst j; exact (s i).output.separate a b (fun e => diff (congrArg (Sigma.mk i) e))
    · exact sep i j eq a b

variable (sep : Apart s)
def entries : (merge s sep).Entry ≃ ((i : I) × (s i).output.Entry) :=
  (Equiv.sigmaCongrLeft (β:=fun z : Rows s => Fin (rowEntries ((s z.1).output.decoration z.2)).1) (row s)).trans
    (Equiv.sigmaAssoc (fun i j => Fin (rowEntries ((s i).output.decoration j)).1))

def owner (a : (merge s sep).Entry) : Fin (RankList.join r).count :=
  let x := entries s sep a
  RankList.put r x.1 ((s x.1).owner x.2)

theorem complete_rank : (merge s sep).rowRank=∑ i,(s i).output.rowRank :=
  ((row s).sum_comp (fun z => (s z.1).output.edges z.2+1-(s z.1).output.verts z.2)).trans (Fintype.sum_sigma _)

theorem owner_bill (i : I) (b : Fin (r i).count) :
    (∑ a∈univ.filter (fun a => owner s sep a=RankList.put r i b),(merge s sep).entryValue a) ≤
      (r i).size b := by
  let f (x : (j : I) × (s j).output.Entry) :=
    if RankList.put r x.1 ((s x.1).owner x.2)=RankList.put r i b then (s x.1).output.entryValue x.2 else 0
  rw [sum_filter]
  change (∑ a,f (entries s sep a))≤_
  rw [(entries s sep).sum_comp f,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · have same (a : (s i).output.Entry) : RankList.put r i ((s i).owner a)=RankList.put r i b ↔ (s i).owner a=b := by
      change (Fintype.equivFin (RankList.Labels r)) _=(Fintype.equivFin (RankList.Labels r)) _ ↔ _
      rw [Equiv.apply_eq_iff_eq,Sigma.mk.inj_iff]; simp
    simpa [f,same,sum_filter] using (s i).charge b
  · intro j _ ne
    apply sum_eq_zero; intro a _
    apply ite_eq_right
    intro eq
    exact (ne (congrArg Sigma.fst ((Fintype.equivFin (RankList.Labels r)).injective eq))).elim
  · simp

def packet : RowPacket G (RankList.join r) K where
  output := merge s sep
  owner := owner s sep
  below a := (s (entries s sep a).1).below (entries s sep a).2 |>.trans_eq (RankList.put_size ..).symm
  retained a := (RankList.put_size ..).trans_le ((s (entries s sep a).1).retained (entries s sep a).2)
  charge b := by
    obtain ⟨⟨i,b⟩,rfl⟩ := (Fintype.equivFin (RankList.Labels r)).surjective b
    exact (owner_bill s sep i b).trans_eq (RankList.put_size ..).symm

end PacketUnion
end DistinctCycleLengths.Structure
end
