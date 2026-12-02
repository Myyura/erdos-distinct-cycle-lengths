module
public import DistinctCycleLengths.StructureDecorationTail

/-! Rank-weighted station and node inventories use the masses of their
actual source laws. Several ranks may be recorded in the same input row. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Exhaustion Stations
open scoped Classical Topology
noncomputable section

structure RankInventory (F : Family) where
  count : Fin F.size→ℕ
  value : (i : Fin F.size) → Fin (count i) → ℕ

namespace RankInventory
variable {F : Family} (s : RankInventory F)
abbrev Label := (i : Fin F.size) × Fin (s.count i)
def size (a : s.Label) := s.value a.1 a.2
def mass (a : s.Label) := (s.size a:ℝ)*(F.model.law a.1).real Set.univ

theorem mass_nonneg (a) : 0≤s.mass a := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

def hist (t : ℕ) := ∑ a,if s.size a=t then s.mass a else 0

theorem hist_sum (T : Finset ℕ) :
    ∑ t∈T,s.hist t = ∑ a,if s.size a∈T then s.mass a else 0 := by
  unfold hist; rw [sum_comm]; simp

theorem hist_bound (t) : 0≤s.hist t ∧ (∑ k∈range t,s.hist k) ≤ ∑ a,s.mass a := by
  constructor
  · apply sum_nonneg; intro a _; split <;> first | exact s.mass_nonneg a | rfl
  · rw [s.hist_sum]; apply sum_le_sum; intro a _; split <;> first | rfl | exact s.mass_nonneg a

/-- Splitting one source station or background block into several smaller
outputs preserves the truncation estimate whenever its rank bill controls
the sum of the returned rank bills. -/
theorem split_tail {H : Family} (o : RankInventory H) (owner : o.Label→s.Label) (K h : ℕ)
    (lower : ∀a,o.size a≤s.size (owner a)) (retained : ∀a,s.size (owner a)≤K)
    (charge : ∀b,(∑ a ∈ univ.filter (fun a => owner a=b),o.mass a)≤s.mass b) :
    (∑ a,if h<o.size a then o.mass a else 0) ≤ ∑ t∈Ico (h+1) (K+1),s.hist t := by
  rw [s.hist_sum]
  let f (a : o.Label) := if h<o.size a then o.mass a else 0
  have group : (∑ b,∑ a ∈ univ.filter (fun a => owner a=b),f a) = ∑ a,f a :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  change (∑ a,f a) ≤ _
  rw [← group]
  apply sum_le_sum; intro b _
  by_cases used : s.size b ∈ Ico (h+1) (K+1)
  · simp only [used,ite_true]
    apply le_trans _ (charge b)
    exact sum_le_sum (fun a _ => by unfold f; split <;> first | rfl | exact o.mass_nonneg a)
  · simp only [used,ite_false]
    apply (sum_eq_zero _).le
    intro a ha
    have eq := (mem_filter.mp ha).2
    have y := retained a
    have x := lower a
    rw [eq] at x y
    have : ¬h<o.size a := fun large => used (mem_Ico.mpr ⟨Nat.succ_le_of_lt (large.trans_le x),Nat.lt_succ_of_le y⟩)
    simp [f,this]

end RankInventory

def rowEntries {m n : ℕ} {G : Edges m n} : Row G → (j : ℕ) × (Fin j → ℕ)
  | .background _ => ⟨1,fun _ => m+1-n⟩
  | .stations r => ⟨r.stationCount,r.stationRank⟩

def returnedInventory (d : Decorated) : RankInventory d.carrier :=
  ⟨fun i => (rowEntries (d.data.row i)).1,fun i => (rowEntries (d.data.row i)).2⟩

private theorem row_entries_tail {m n : ℕ} {G : Edges m n} (r : Row G) (h : ℕ) (mass : ℝ) :
    (returnedRank r h:ℝ)*mass = ∑ a : Fin (rowEntries r).1,
      if h<(rowEntries r).2 a then ((rowEntries r).2 a:ℝ)*mass else 0 := by
  cases r with
  | background b =>
    change _ = ∑ _ : Fin 1,if h<m+1-n then ((m+1-n:ℕ):ℝ)*mass else 0
    simp [returnedRank,ite_mul]
  | stations r =>
    change _ = ∑ a : Fin r.stationCount,if h<r.stationRank a then (r.stationRank a:ℝ)*mass else 0
    simp [returnedRank,Row.rankTail,Nat.cast_sum,Finset.sum_mul,ite_mul]

theorem returned_inventory_tail (d : Decorated) (h : ℕ) :
    returnedTail d h = ∑ a,if h<(returnedInventory d).size a then (returnedInventory d).mass a else 0 := by
  unfold returnedTail
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  exact row_entries_tail (d.data.row i) h ((d.carrier.model.law i).real Set.univ)

end
end DistinctCycleLengths.Structure
