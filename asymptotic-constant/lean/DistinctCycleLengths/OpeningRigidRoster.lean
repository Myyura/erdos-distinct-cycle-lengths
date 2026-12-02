module
public import DistinctCycleLengths.OpeningNetworkRoster

/-! The rigid inventory records one full skeleton rank for each unit of
apex excess, and one reduced skeleton rank for each positive disjoint
child. Its total is controlled by the two remaining path budgets. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRoster
open Finset Mesh RigidApex NetworkBudget
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ)

def off (x : V) := (children ρ x).filter (fun y => (Q.view x).stats.disj y ∧ 0<(Q.nets y).excess)
def big (U : ℕ) := univ.filter (fun x => rigid Q x ∧ U<(Q.view x).stats.s)
def apexFees (U : ℕ) := ∑x∈big Q U,(Q.view x).stats.a
def offFees (U : ℕ) := ∑x∈big Q U,(off Q x).card

def rigidList (x : V) : RankList :=
  RankList.ofLabels (fun z : Fin (Q.view x).stats.a ⊕ ↥(off Q x) =>
    if rigid Q x then z.elim (fun _ => (Q.view x).stats.s) (fun _ => (Q.view x).stats.s-2) else 0)
def branches := RankList.join (rigidList Q)

theorem rigid_total (x : V) :
    (rigidList Q x).total = if rigid Q x then (Q.view x).stats.a*(Q.view x).stats.s+
      (off Q x).card*((Q.view x).stats.s-2) else 0 := by
  rw [rigidList,RankList.total_labels,Fintype.sum_sum_type]
  by_cases h : rigid Q x <;> simp [h]

theorem branches_total (H : DeletionInputs) : (branches Q).total ≤ 8001*(Q.nets ρ.root).paths := by
  have budgets := (rooted_path_budget Q H).2
  have bound (x : V) : (off Q x).card*((Q.view x).stats.s-2) ≤
      ∑y∈(children ρ x).filter ((Q.view x).stats.disj),((Q.view x).stats.s-2)*(Q.nets y).excess := by
    let s := (Q.view x).stats.s-2
    have le (y) (hy : y∈off Q x) : s≤s*(Q.nets y).excess :=
      (Nat.mul_one s).symm.le.trans (Nat.mul_le_mul_left _ (mem_filter.mp hy).2.2)
    calc _ = ∑ _∈off Q x,s := by simp [s]
         _ ≤ ∑ y∈off Q x,s*(Q.nets y).excess := sum_le_sum le
         _ ≤ _ := sum_le_sum_of_subset (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
  rw [branches,RankList.total_join]
  simp_rw [rigid_total,←sum_filter,sum_add_distrib]
  have offLe := sum_le_sum (s:=univ.filter (rigid Q)) (fun x _ => bound x)
  have same : univ.filter (rigid Q)=univ.filter (fun x => (Q.view x).stats.kind=.rigid) := by ext; simp [rigid]
  rw [←same] at budgets
  have b1 : (∑x∈univ.filter (rigid Q),(Q.view x).stats.a*(Q.view x).stats.s)≤8000*((Q.nets ρ.root).paths-1) := budgets.1
  have b2 := offLe.trans budgets.2
  apply le_trans _ (show 8000*((Q.nets ρ.root).paths-1)+((Q.nets ρ.root).paths-1)≤8001*(Q.nets ρ.root).paths by omega)
  apply Nat.add_le_add
  · convert b1 using 2
  · convert b2 using 2

theorem fees (U : ℕ) (hu : 4≤U) :
    apexFees Q U+offFees Q U ≤ (branches Q).select (fun s => U≤2*s) := by
  rw [branches,RankList.select_join]
  change (∑ x∈big Q U,(Q.view x).stats.a)+(∑x∈big Q U,(off Q x).card) ≤ _
  rw [←sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (big Q U)))
  apply sum_le_sum
  intro x hx
  obtain ⟨hr,large⟩ := (mem_filter.mp hx).2
  have h1 : U≤2*(Q.view x).stats.s := by omega
  have h2 : U≤2*((Q.view x).stats.s-2) := by omega
  rw [rigidList,RankList.select_labels]
  calc _ = (univ : Finset (Fin (Q.view x).stats.a ⊕ ↥(off Q x))).card := by simp
       _ ≤ _ := card_le_card (fun z _ => by rcases z with z|z <;> simp [hr,h1,h2])

end DistinctCycleLengths.Structure.NetworkRoster
end
