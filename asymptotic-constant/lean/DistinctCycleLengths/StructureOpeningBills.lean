module
public import DistinctCycleLengths.StructureRankInventory

/-! Charges for detaching high-rank subtrees and opening large rigid
skeletons. Each occurrence in a source row is integrated against that
row's original mass, including repeated interfaces of the same size. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Exhaustion Stations
open scoped Classical Topology
noncomputable section

namespace RankInventory
variable {F : Family} (s : RankInventory F)
def occurrences (p : ℕ→Prop) := ∑ a : s.Label,if p (s.size a) then (F.model.law a.1).real Set.univ else 0

theorem threshold_bill (K : ℕ) :
    (K:ℝ)*s.occurrences (K < ·) ≤ ∑ a,s.mass a := by
  unfold occurrences; rw [mul_sum]; apply sum_le_sum; intro a _
  split
  · next high => exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr high.le) measureReal_nonneg
  · rw [mul_zero]; exact s.mass_nonneg _

theorem rigid_bill (U : ℕ) :
    (U:ℝ)*s.occurrences (fun t => U≤2*t) ≤ 2*∑ a,s.mass a := by
  unfold occurrences; rw [mul_sum,mul_sum]; apply sum_le_sum; intro a _
  split
  · next large =>
      have le : (U:ℝ)≤2*(s.size a:ℝ) := by exact_mod_cast large
      exact (mul_le_mul_of_nonneg_right le measureReal_nonneg).trans_eq (mul_assoc ..)
  · rw [mul_zero]; exact mul_nonneg (by norm_num) (s.mass_nonneg _)

end RankInventory

/-- Output station/background ranks carry original owners. Owners can be
split into several background blocks. The two count inventories register
the high-rank and large-skeleton charges before taking any subsequence. -/
structure Opening {F : Family} (ranks rigid : RankInventory F) (K U : ℕ) (A : ℝ) where
  result : Decorated
  owner : (returnedInventory result).Label → ranks.Label
  below : ∀a,(returnedInventory result).size a ≤ ranks.size (owner a)
  retained : ∀a,ranks.size (owner a) ≤ K
  bill : ∀b,(∑ a∈univ.filter (fun a => owner a=b),(returnedInventory result).mass a) ≤ ranks.mass b
  capacity : result.carrier.cycles≤F.cycles
  rank : result.carrier.rank≤F.rank
  cost : result.carrier.cost≤F.cost
  lost : F.rank-result.carrier.rank ≤ A*((∑ i,(F.model.law i).real Set.univ)+
    ((U:ℝ)+1)*ranks.occurrences (K < ·)+rigid.occurrences (fun t => U≤2*t))

theorem opening_loss {F : Family} {r q : RankInventory F} {A R V : ℝ} {j U : ℕ}
    (o : Opening r q (U^2) U A) (up : 1≤U) (uj : U≤j) (ap : 0≤A)
    (small : (j:ℝ)*(∑ i,(F.model.law i).real Set.univ)≤R)
    (budget : (∑ a,r.mass a)≤V) (rigid : (∑ a,q.mass a)≤V) :
    F.rank-o.result.carrier.rank ≤ A*(R+4*V)/U := by
  have u1 : (1:ℝ)≤U := by exact_mod_cast up
  have u : 0<(U:ℝ) := zero_lt_one.trans_le u1
  have q1 := (q.rigid_bill U).trans (mul_le_mul_of_nonneg_left rigid (by norm_num))
  have b1 := (r.threshold_bill (U^2)).trans budget
  push_cast at b1
  have nonneg : 0≤r.occurrences (U^2 < ·) := sum_nonneg fun a _ => by split <;> first | exact measureReal_nonneg | rfl
  have down := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr uj)
    (sum_nonneg (s:=univ) fun i _ => (measureReal_nonneg (μ:=F.model.law i) (s:=Set.univ)))
  apply o.lost.trans
  rw [le_div_iff₀ u]
  have order : (U:ℝ)*(U+1) ≤ 2*(U:ℝ)^2 := by nlinarith only [mul_nonneg u.le (sub_nonneg.mpr u1)]
  have count := mul_le_mul_of_nonneg_right order nonneg
  have spent : (U:ℝ)*((∑ i,(F.model.law i).real Set.univ)+
      ((U:ℝ)+1)*r.occurrences (U^2 < ·)+q.occurrences (fun t => U≤2*t)) ≤ R+4*V := by
    linarith only [small,down,q1,b1,count]
  exact (mul_comm ..).le.trans ((mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left spent ap))

end
end DistinctCycleLengths.Structure
