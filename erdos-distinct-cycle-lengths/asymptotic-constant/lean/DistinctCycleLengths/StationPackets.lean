module
public import DistinctCycleLengths.StationTreeCut

/-! Repeated centroid splits give ordinary packets with edge-disjoint
actual Steiner trees and at most three groups per unit of normalized
station-path mass, apart from a possible final underweight group. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]
variable (T : SimpleGraph V) (tree : T.IsTree) (site : I → V) (w : I → ℕ)

structure PacketPlan (s : Finset I) (k : ℕ) where
  groups : Finset (Finset I)
  cover : groups.biUnion id=s
  member : ∀ g∈groups, g.Nonempty ∧ g⊆s ∧ (∑ i∈g,w i) ≤ k ∧ (g=s ∨ k < 3*∑ i∈g,w i)
  separated : ∀ g∈groups, ∀ h∈groups, g≠h → Disjoint g h ∧ Disjoint (hull T tree site g) (hull T tree site h)

theorem packets (s : Finset I) (k : ℕ) (ne : s.Nonempty) (small : ∀ i∈s,3*w i≤k) :
    Nonempty (PacketPlan T tree site w s k) := by
  classical
  generalize eq : ∑ i∈s,w i = N
  induction N using Nat.strong_induction_on generalizing s with
  | h N ih =>
    by_cases done : N≤k
    · refine ⟨⟨{s},by simp,?_,?_⟩⟩
      · intro g hg; obtain rfl := mem_singleton.mp hg; exact ⟨ne,Subset.rfl,eq ▸ done,Or.inl rfl⟩
      · intro g hg h hh no; exact (no ((mem_singleton.mp hg).trans (mem_singleton.mp hh).symm)).elim
    have cap (i) (hi : i∈s) : 3*w i≤2*∑ j∈s,w j := by have := small i hi; omega
    obtain ⟨a,b,cover,apart,edge,wa,wb⟩ := split_group T tree site w s cap
    have sum : (∑ i∈a,w i)+(∑ i∈b,w i) = N := (sum_union apart).symm.trans (cover ▸ eq)
    have aa : a⊆s := cover ▸ subset_union_left
    have bb : b⊆s := cover ▸ subset_union_right
    have na : a.Nonempty := by by_contra! empty; simp [empty] at sum wa wb; omega
    have nb : b.Nonempty := by by_contra! empty; simp [empty] at sum wa wb; omega
    obtain ⟨P⟩ := ih (∑ i∈a,w i) (by omega) a na (fun i hi => small i (aa hi)) rfl
    obtain ⟨Q⟩ := ih (∑ i∈b,w i) (by omega) b nb (fun i hi => small i (bb hi)) rfl
    refine ⟨⟨P.groups ∪ Q.groups,by rw [union_biUnion,P.cover,Q.cover,cover],?_,?_⟩⟩
    · intro g hg
      rcases mem_union.mp hg with hg|hg
      · obtain ⟨ne,sub,size,alt⟩ := P.member g hg
        exact ⟨ne,sub.trans aa,size,Or.inr (alt.elim (fun e => by rw [e]; omega) id)⟩
      · obtain ⟨ne,sub,size,alt⟩ := Q.member g hg
        exact ⟨ne,sub.trans bb,size,Or.inr (alt.elim (fun e => by rw [e]; omega) id)⟩
    · intro g hg h hh different
      have cross {x y} (xp : x∈P.groups) (yq : y∈Q.groups) :
          Disjoint x y ∧ Disjoint (hull T tree site x) (hull T tree site y) :=
        ⟨apart.mono (P.member _ xp).2.1 (Q.member _ yq).2.1,
          edge.mono (hull_mono T tree site (P.member _ xp).2.1) (hull_mono T tree site (Q.member _ yq).2.1)⟩
      rcases mem_union.mp hg with gp|gq <;> rcases mem_union.mp hh with hp|hq
      · exact P.separated g gp h hp different
      · exact cross gp hq
      · exact ⟨(cross hp gq).1.symm,(cross hp gq).2.symm⟩
      · exact Q.separated g gq h hq different

omit [Fintype V] [Fintype I] in
theorem PacketPlan.group_charge {s : Finset I} {k : ℕ} (p : PacketPlan T tree site w s k) :
    (p.groups.card-1)*k ≤ 3*∑ i∈s,w i := by
  classical
  have each (g) (hg : g∈p.groups.erase s) : k ≤ 3*∑ i∈g,w i :=
    ((p.member _ (mem_of_mem_erase hg)).2.2.2.resolve_left (ne_of_mem_erase hg)).le
  have cost := sum_le_sum each
  rw [sum_const,smul_eq_mul] at cost
  have small := sum_le_sum_of_subset (f:=fun g : Finset I => 3*(∑ i∈g,w i)) (erase_subset s p.groups)
  have total : (∑ g∈p.groups,3*(∑ i∈g,w i)) = 3*(∑ i∈s,w i) := by
    rw [← mul_sum]
    congr 1
    exact (sum_biUnion (s:=p.groups) (t:=id) (f:=w) (fun g hg h hh ne => (p.separated g hg h hh ne).1)).symm.trans
      (congrArg (fun z : Finset I => ∑ i∈z,w i) p.cover)
  rw [total] at small
  exact (Nat.mul_le_mul_right k (by by_cases h : s∈p.groups <;> simp [h])).trans (cost.trans small)

end DistinctCycleLengths.Stations
