module
public import DistinctCycleLengths.StructureOpeningGraph

/-! Uniform rank tails for the low-rank background and every station
produced by the second threshold. These bounds hold at every index. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Poisson Mesh.Subdivision MetricTrees Exhaustion Stations
open scoped Classical Topology

def UniformRank (S : ℕ→Decorated) := ∀ε : ℝ,0<ε → ∃h,∀j,returnedTail (S j) h≤ε

theorem returned_mono {m n : ℕ} {G : Edges m n} (r : Row G) {h k : ℕ} (le : h≤k) :
    returnedRank r k≤returnedRank r h := by
  cases r with
  | background _ => simp only [returnedRank]; split_ifs <;> omega
  | stations t =>
    simp only [returnedRank,Row.rankTail]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega

theorem tail_mono (D : Decorated) {h k : ℕ} (le : h≤k) : returnedTail D k≤returnedTail D h :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (returned_mono (D.data.row i) le)) measureReal_nonneg)

theorem returned_join (D B : Decorated) (h : ℕ) :
    returnedTail (D.join B) h=returnedTail D h+returnedTail B h := by
  let e := (Fintype.equivFin (Fin D.carrier.size ⊕ Fin B.carrier.size)).symm
  let F := D.carrier.model.join B.carrier.model
  let p := D.data.join B.data
  let f (i) : ℝ := (returnedRank (p.row i) h:ℝ)*(F.law i).real Set.univ
  exact (e.sum_comp f).trans (Fintype.sum_sum_type f)

theorem UniformRank.join {S T : ℕ→Decorated} (hs : UniformRank S) (ht : UniformRank T) :
    UniformRank (fun j => (S j).join (T j)) := by
  intro ε ep
  obtain ⟨a,A⟩ := hs _ (half_pos ep)
  obtain ⟨b,B⟩ := ht _ (half_pos ep)
  refine ⟨max a b,fun j => ?_⟩
  rw [returned_join]
  have l := (tail_mono (S j) (le_max_left a b)).trans (A j)
  have r := (tail_mono (T j) (le_max_right a b)).trans (B j)
  linarith

theorem UniformRank.all_tails {S : ℕ→Decorated} (hs : UniformRank S) :
    ∀ ε : ℝ,0<ε → ∃ H : ℕ,∀ h≥H,∀ j,
    returnedTail (S j) h≤ε ∧ (S j).data.stationTail h≤ε ∧ (S j).data.backgroundTail h≤ε := by
  intro ε ep
  obtain ⟨t,low⟩ := hs (ε/2) (half_pos ep)
  refine ⟨max t (2^t),?_⟩
  intro h hi j
  let d := S j
  have lh := (le_max_left ..).trans hi
  have lt := (le_max_right ..).trans hi
  have r := (tail_mono d lh).trans (low j)
  refine ⟨r.trans (half_le_self ep.le),?_,?_⟩
  · exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (returned_station (d.data.row i) lh))
      (measureReal_nonneg (μ:=d.carrier.model.law i) (s:=Set.univ)))).trans ((low j).trans (half_le_self ep.le))
  · have b : d.data.backgroundTail h≤2*returnedTail d t := by
      unfold Decoration.backgroundTail returnedTail
      rw [mul_sum]; apply sum_le_sum; intro i _
      let := (d.carrier.adm i).1
      have conn : spans (d.carrier.model.graph i) univ := by simpa [spans] using (cut_iff_vertex _ _).mp (d.carrier.adm i).2.1
      exact (returned_background _ conn _ (d.carrier.adm i).2.2.2 lt).trans_eq (mul_assoc ..)
    exact b.trans (by dsimp only [d]; linarith only [low j])

theorem first_rank_selection (S : ℕ→Family) (block : ∀j,(S j).Blocks) {R : ℝ} (bound : ∀j,(S j).rank≤R) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ UniformRank (fun j => savedBlocks (S (φ j)) (block _) j) := by
  let f (j : ℕ) (_ : Unit) (t : ℕ) := rankMass (S j) t
  obtain ⟨φ,_,inc,_,_,tails⟩ := tight_below_threshold f
    (fun j _ t => (rank_hist_bounded (S j) t).1) (fun j _ t => ((rank_hist_bounded (S j) t).2).trans (bound j))
  refine ⟨φ,inc,?_⟩
  intro ε ep
  obtain ⟨h,tail⟩ := tails ε ep
  refine ⟨h,fun j => ?_⟩
  let F := S (φ j)
  have eq : returnedTail (savedBlocks F (block _) j) h=rankTail (F.pick (rankLabels F j)).model h := by
    unfold returnedTail rankTail
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    change ((if h<_ then _ else 0 : ℕ):ℝ)*_=_
    simp only [savedBlocks,rankAt,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul]
  rw [eq,saved_rank_tail]
  exact (sum_le_sum_of_subset_of_nonneg (fun _ ht => mem_Ico.mpr ⟨Nat.le_of_succ_le (mem_Ico.mp ht).1,(mem_Ico.mp ht).2⟩)
    (fun t _ _ => (rank_hist_bounded F t).1)).trans (tail j ())

end DistinctCycleLengths.Structure
