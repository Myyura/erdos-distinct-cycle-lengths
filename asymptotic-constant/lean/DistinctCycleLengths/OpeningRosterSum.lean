module
public import DistinctCycleLengths.StructureOpeningGraph

/-! Taking a disjoint union of finite rank lists retains the individual
owner of each entry. Totals and threshold counts are additive. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh
open scoped Classical
namespace RankList
variable {I : Type} [Fintype I]
def ofLabels (f : I→ℕ) : RankList := ⟨Fintype.card I,fun b => f ((Fintype.equivFin I).symm b)⟩

theorem total_labels (f : I→ℕ) : (ofLabels f).total=∑ i,f i :=
  (Fintype.equivFin I).symm.sum_comp f

theorem select_sum (q : RankList) (p : ℕ→Prop) :
    q.select p=∑ i : Fin q.count,if p (q.size i) then 1 else 0 := by
  simp [select]

theorem select_labels (f : I→ℕ) (p : ℕ→Prop) :
    (ofLabels f).select p=(univ.filter (fun i => p (f i))).card := by
  rw [select_sum]
  exact ((Fintype.equivFin I).symm.sum_comp (fun i => if p (f i) then 1 else 0)).trans
    (by simp)

variable (r : I→RankList)
abbrev Labels := (i : I) × Fin (r i).count
def join : RankList := ofLabels (fun z : Labels r => (r z.1).size z.2)
def put (i : I) (a : Fin (r i).count) : Fin (join r).count := Fintype.equivFin (Labels r) ⟨i,a⟩
theorem put_size (i : I) (a : Fin (r i).count) : (join r).size (put r i a)=(r i).size a := by
  exact congrArg (fun z : Labels r => (r z.1).size z.2) ((Fintype.equivFin (Labels r)).symm_apply_apply ⟨i,a⟩)

theorem total_join : (join r).total=∑ i,(r i).total := (total_labels _).trans (Fintype.sum_sigma _)

theorem select_join (p : ℕ→Prop) : (join r).select p=∑ i,(r i).select p := by
  rw [select_sum]
  simp_rw [select_sum]
  apply Eq.trans ((Fintype.equivFin (Labels r)).symm.sum_comp
    (fun z => if p ((r z.1).size z.2) then 1 else 0))
  exact Fintype.sum_sigma _

def empty : RankList := ⟨0,Fin.elim0⟩
@[simp] theorem total_empty : empty.total=0 := by simp [total,empty]
@[simp] theorem select_empty (p : ℕ→Prop) : empty.select p=0 := by rw [select_sum]; exact sum_eq_zero (fun i _ => Fin.elim0 i)
end RankList

structure RowPacket {m n : ℕ} (G : Edges m n) (r : RankList) (K : ℕ) where
  output : RowOpening G
  owner : output.Entry → Fin r.count
  below : ∀t,output.entryValue t ≤ r.size (owner t)
  retained : ∀t,r.size (owner t) ≤ K
  charge : ∀b,(∑ t∈univ.filter (fun t => owner t=b),output.entryValue t) ≤ r.size b

variable {m n K U : ℕ} {G : Edges m n} {r q : RankList} {A : ℝ}

def GraphOpening.packet (z : GraphOpening G r q K U A) : RowPacket G r K :=
  ⟨z.output,z.owner,z.below,z.retained,z.charge⟩

def RowOpening.empty (G : Edges m n) : RowOpening G := {
    rows := 0
    edges i := i.elim0
    verts i := i.elim0
    graph i := i.elim0
    decoration i := i.elim0
    connected i := i.elim0
    group i := i.elim0
    nonempty i := i.elim0
    separate := fun a => Fin.elim0 a.1
    cycles i := i.elim0 }

def RowPacket.empty (G : Edges m n) (r : RankList) (K : ℕ) : RowPacket G r K where
  output := RowOpening.empty G
  owner t := Fin.elim0 t.1
  below t := Fin.elim0 t.1
  retained t := Fin.elim0 t.1
  charge _ := (sum_eq_zero (fun t _ => Fin.elim0 t.1)).le.trans (Nat.zero_le _)

@[simp] theorem RowPacket.empty_rank : (RowPacket.empty G r K).output.rowRank=0 := by rw [RowOpening.rowRank]; exact sum_eq_zero (fun i _ => Fin.elim0 i)

end DistinctCycleLengths.Structure
end
