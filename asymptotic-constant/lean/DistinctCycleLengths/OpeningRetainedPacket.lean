module
public import DistinctCycleLengths.OpeningPush

/-! The retained light stations keep their individual source rank entries.
The remaining networks are counted once each at detachment. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees NetworkBudget
open scoped Classical
variable {m n K : ℕ} {G : Edges m n} (t : EmbeddedTree G)

def EmbeddedTree.stations : RankList := ⟨t.row.stationCount,t.row.stationRank⟩
def EmbeddedTree.light (K : ℕ) := univ.filter (fun i => t.row.stationRank i≤K)

theorem EmbeddedTree.heavy_count : (univ\t.light K).card=t.stations.select (K<·) := by
  unfold RankList.select EmbeddedTree.stations
  congr 1
  ext z
  simp [EmbeddedTree.light]

theorem charge_of_injection {X Y : Type} [Fintype X] [DecidableEq Y] (v : X→ℕ) (w : Y→ℕ)
    (f : X→Y) (inj : Function.Injective f) (bound : ∀ x,v x≤w (f x)) (b : Y) :
    (∑ x∈univ.filter (fun x => f x=b),v x) ≤ w b := by
  let s := univ.filter (fun x => f x=b)
  have cap : s.card≤1 := card_le_one.mpr (fun _ hx _ hy => inj (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm))
  calc (∑ x∈s,v x) ≤ ∑ _∈s,w b := sum_le_sum (fun x hx => (bound x).trans_eq (congrArg w (mem_filter.mp hx).2))
       _ = s.card*w b := by simp
       _ ≤ w b := (Nat.mul_le_mul_right (w b) cap).trans_eq (one_mul _)

variable {t}
def Retained.packet {K} (h : Retained t (t.light K)) : RowPacket G t.stations K := by
  let f (a : h.tree.opening.Entry) := (h.index a.2).val
  have bound (a) : h.tree.opening.entryValue a≤t.stations.size (f a) := (h.sameRank a.2).le
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    obtain rfl : i=j := (Subsingleton.elim (α:=Fin 1) i j)
    exact congrArg (Sigma.mk i) (h.index.injective (Subtype.ext eq))
  exact ⟨h.tree.opening,f,bound,(fun a => (mem_filter.mp (h.index a.2).property).2),
    charge_of_injection _ _ f inj bound⟩

structure LightPacket (t : EmbeddedTree G) (K : ℕ) where
  packet : RowPacket G t.stations K
  upper : packet.output.rowRank+(∑ i∈univ\t.light K,(t.net i).rank)≤t.m+1-t.n
  lower : t.m+1-t.n≤packet.output.rowRank+(∑ i∈univ\t.light K,(t.net i).rank)+t.stations.select (K<·)
  avoids : ∀a : packet.output.Label,∀ e∈packet.output.group a.1 a.2,∀i,i∉t.light K →
    ∀ b,e≠(t.networkInto i).edge b

variable (t)
def EmbeddedTree.lightPacket (K : ℕ) : LightPacket t K := by
  let L := t.light K
  by_cases ne : L.Nonempty
  · let h := (t.retain L ne).some
    have rank : h.packet.output.rowRank=h.tree.m+1-h.tree.n := by simp [Retained.packet,RowOpening.rowRank,EmbeddedTree.opening]
    have bill := Retained.charge t h ne
    refine ⟨h.packet,?_,?_,?_⟩
    · rw [rank]
      exact (Nat.le_add_right _ _).trans bill.ge
    · rw [rank,←t.heavy_count]; exact bill.le
    · intro a e he i hi b
      obtain rfl : e=h.tree.edge a.2 := mem_singleton.mp he
      exact h.noDetached _ i hi b
  · have empty := not_nonempty_iff_eq_empty.mp ne
    have bill := t.charge_detach_all
    refine ⟨RowPacket.empty _ _ _,?_,?_,fun a => Fin.elim0 a.1⟩
    · change _+(∑ i∈univ\L,(t.net i).rank)≤_
      rw [RowPacket.empty_rank,empty,sdiff_empty,zero_add]
      by_cases pos : 1≤t.row.stationCount
      · have h := t.row.rank_eq pos
        change (∑ i,t.row.stationRank i)≤_
        omega
      · exact (sum_eq_zero (fun i _ => False.elim (by have := i.isLt; omega))).le.trans (Nat.zero_le _)
    · rw [RowPacket.empty_rank,zero_add,←t.heavy_count]
      change _ ≤ (∑ i∈univ\L,(t.net i).rank)+(univ\L).card
      simpa [empty] using bill

end DistinctCycleLengths.Structure
end
