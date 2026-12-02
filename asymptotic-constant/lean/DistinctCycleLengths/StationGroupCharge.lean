module
public import DistinctCycleLengths.StationGroupSplit
public import DistinctCycleLengths.StationLimitRows

/-! Charging the rank loss of a concrete partition directly to the
threshold coordinates used by the subsequence estimate. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Cutoff RigidApex
open scoped Classical
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

def TreeRow.pathCount (i : Fin r.stationCount) := (terminalPaths r.station i).card
def TreeRow.lightStations (k : ℕ) (ε : ℝ) := univ.filter fun i => r.pathCount i ≤ ⌊ε*k⌋₊

theorem TreeRow.light_plan {k : ℕ} {ε : ℝ} (ep : 0≤ε) (small : 3*ε≤1) :
    Nonempty (MixedPlan r r.pathCount (r.lightStations k ε) k) := by
  apply grouped_stations
  intro i hi
  have paths := (mem_filter.mp hi).2
  have floor : (⌊ε*k⌋₊:ℝ) ≤ ε*k := Nat.floor_le (by positivity)
  have cost := (Nat.cast_le (α:=ℝ)).mpr paths
  exact_mod_cast (show 3*(r.pathCount i:ℝ) ≤ k by nlinarith only [cost,floor,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) k)])

theorem TreeRow.real_rank_charge {V k : ℕ} {ε : ℝ} (many : V<r.stationCount) (enough : 2≤r.stationCount)
    (kp : 0<k) (plan : MixedPlan r r.pathCount (r.lightStations k ε) k) :
    2*((m+1-n:ℕ):ℝ)-((6/k)*((Row.stations r).atom.clipped V k:ℝ)+
      2*((Row.stations r).atom.high V ⌊ε*k⌋₊:ℝ)) ≤
      2*(∑ p∈plan.pieces,(pieceRank G p:ℝ)) := by
  let light := r.lightStations k ε
  have code : ((Row.stations r).atom.high V ⌊ε*k⌋₊) = (univ\light).card := by
    change (if V<r.stationCount ∧ 2≤r.stationCount then (univ.filter (fun i => ⌊ε*k⌋₊ < r.pathCount i)).card else 0) = _
    simp only [many,enough,and_self,ite_true]
    congr 1
    ext i
    simp [light,TreeRow.lightStations]
  have packed : (∑ i∈light,r.pathCount i) ≤ (Row.stations r).atom.clipped V k := by
    change _ ≤ if V<r.stationCount ∧ 2≤r.stationCount then ∑ i,min (r.pathCount i) k else 0
    simp only [many,enough,and_self,ite_true]
    have capped (i) (hi : i∈light) : r.pathCount i≤k := by
      obtain ⟨s,hs,his⟩ := mem_biUnion.mp (show i∈plan.groups.biUnion id from plan.cover.symm ▸ mem_univ i)
      have h := plan.member s hs
      rcases h.2 with normal|⟨j,hj,rfl⟩
      · exact (single_le_sum (fun _ _ => Nat.zero_le _) his).trans normal.2
      · have eq : i=j := mem_singleton.mp his
        exact (hj (eq ▸ hi)).elim
    calc
      _ = ∑ i∈light,min (r.pathCount i) k := sum_congr rfl (fun i hi => (min_eq_left (capped i hi)).symm)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have charge := plan.rank_charge (by omega)
  have eul := plan.euler_loss (by omega)
  have mul := Nat.mul_le_mul_right k eul
  rw [Nat.add_mul] at mul
  have bill := Nat.add_le_add_left plan.charge ((∑ p∈plan.pieces,pieceRank G p)*k)
  have final := mul.trans bill
  rw [← code] at final
  have cost : ((m+1-n:ℕ):ℝ)*k ≤ (∑ p∈plan.pieces,(pieceRank G p:ℝ))*(k:ℝ)+
      (3*(∑ i∈light,(r.pathCount i:ℝ))+(k:ℝ)*((Row.stations r).atom.high V ⌊ε*k⌋₊:ℝ)) := by exact_mod_cast final
  have clip : (∑ i∈light,(r.pathCount i:ℝ)) ≤ ((Row.stations r).atom.clipped V k:ℝ) := by exact_mod_cast packed
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  have hc : (6/(k:ℝ))*((Row.stations r).atom.clipped V k:ℝ)*(k:ℝ)=6*((Row.stations r).atom.clipped V k:ℝ) := by field_simp
  apply (mul_le_mul_iff_left₀ kpos).mp
  nlinarith only [cost,clip,hc]

end DistinctCycleLengths.Stations
