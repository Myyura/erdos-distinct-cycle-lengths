module

public import DistinctCycleLengths.CutoffGrid
public import DistinctCycleLengths.CutoffExponential
public import DistinctCycleLengths.SeedLabels
public import DistinctCycleLengths.SeedBound
public import DistinctCycleLengths.MeshRounding

/-! The paper's Lemma 3.2, started from an actual connected simple graph
with distinct cycle lengths. Exponential edge laws and the clock process
produce a finite Borel family of cyclic blocks. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily Subdivision
open scoped Classical BigOperators
noncomputable section
variable {n k : ℕ} {H : SimpleGraph (Fin n)}

theorem seed_square_le_four (conn : H.Connected) (distinct : DistinctLengths H) (mpos : 0 < edgeCount H) :
    (rank H:ℝ)^2 / edgeCount H ≤ 4 := by
  have hp : 0 < (edgeCount H:ℝ) := by exact_mod_cast mpos
  have h := rank_le_twice_sqrt_sub_one conn distinct mpos
  apply (div_le_iff₀ hp).mpr
  have le : (rank H:ℝ) ≤ 2*Real.sqrt (edgeCount H) := by linarith
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (rank H) : 0 ≤ (rank H:ℝ)) le 2
  nlinarith [Real.sq_sqrt hp.le]

theorem cut_from_labels {m n k : ℕ} (G : Edges m n) (hn : 0<n) (hm : 0<m)
    (conn : connectedOn G univ univ = true)
    (distinct : Set.InjOn (fun s : Finset (Fin m) => s.card) ↑(cycles G))
    (rpos : 0 < m+1-n) (hk : 4 ≤ k) :
    ∃ F : MetricFamily (Small G k), F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      (∀ p, isCyclicBlock (F.graph p) = true) ∧ (∀ p, (cycles (F.graph p)).card ≤ k^2) ∧
      ((m+1-n : ℕ):ℝ)^2/m - (2*(((m+1-n : ℕ):ℝ)^2/m)+8*Real.log k+4)/k ≤
        2*F.integratedRank-F.integratedCost := by
  let r : ℝ := (m+1-n : ℕ)
  let M : ℝ := m
  let a : ℝ := r/M
  have mp : 0 < M := by dsimp only [M]; exact_mod_cast hm
  have rp : 0 < r := by dsimp only [r]; exact_mod_cast rpos
  have ap : 0 < a := div_pos rp mp
  let F := (prototype G).dilate a
  obtain ⟨finite,_,pos,ci⟩ := (prototype G).dilate_admissible ap (prototype_admissible G conn) 0
  let μ := F.law 0
  have cap := (prototype G).dilate_capacity ap (prototype_capacity G distinct)
  change (∑ i : Fin 1, ∑ C ∈ cycles (F.graph i), (F.law i).map (lengthOn C)) ≤ volume at cap
  rw [Fin.sum_univ_one] at cap
  have ir : F.integratedRank = r^2/M := by
    rw [MetricFamily.dilate_rank _ ap,prototype_rank]
    change (r/M)*r = r^2/M
    ring
  have ic : F.integratedCost = r^2/M := by
    rw [MetricFamily.dilate_cost _ ap,prototype_cost]
    change (r/M)^2*M = r^2/M
    field_simp
  rw [integratedRank,Fin.sum_univ_one] at ir
  rw [integratedCost,Fin.sum_univ_one] at ic
  change ∑ C ∈ cycles G, μ.map (lengthOn C) ≤ volume at cap
  change r*μ.real Set.univ = r^2/M at ir
  change (∫ w, lengthOn univ w ∂μ) = r^2/M at ic
  exact @cutoff_law m n k G hn hk μ finite pos ci cap (r^2/M) ir ic


theorem grid_cut_blocks (conn : H.Connected) (distinct : DistinctLengths H)
    (rpos : 0 < rank H) (hk : 4 ≤ k) :
    ∃ F : MetricFamily (Small (labelsOf H) k), F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      (∀ p, isCyclicBlock (F.graph p) = true) ∧ (∀ p, (cycles (F.graph p)).card ≤ k^2) ∧
      (rank H:ℝ)^2/edgeCount H - (2*((rank H:ℝ)^2/edgeCount H)+8*Real.log k+4)/k ≤
        2*F.integratedRank-F.integratedCost := by
  have hn : 0 < n := (Classical.choice conn.nonempty).isLt.trans_le' (Nat.zero_le _)
  have hm : 0 < edgeCount H := by unfold rank at rpos; omega
  exact cut_from_labels (labelsOf H) hn hm (labels_connected conn) (labels_distinct distinct) rpos hk

theorem grid_cut (conn : H.Connected) (distinct : DistinctLengths H)
    (rpos : 0 < rank H) (_mpos : 0 < edgeCount H) (hk : 4 ≤ k) :
    ∃ F : MetricFamily (Small (labelsOf H) k), F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      (∀ p, (cycles (F.graph p)).card ≤ k^2) ∧
      (rank H:ℝ)^2/edgeCount H - (2*((rank H:ℝ)^2/edgeCount H)+8*Real.log k+4)/k ≤
        2*F.integratedRank-F.integratedCost := by
  obtain ⟨F,adm,cap,-,counts,net⟩ := grid_cut_blocks conn distinct rpos hk
  exact ⟨F,adm,cap,counts,net⟩

theorem seed_mesh_bound (conn : H.Connected) (distinct : DistinctLengths H)
    (rpos : 0 < rank H) (mpos : 0 < edgeCount H) (hk : 4 ≤ k) :
    (rank H:ℝ)^2/edgeCount H - (2*((rank H:ℝ)^2/edgeCount H)+8*Real.log k+6)/k ≤ meshValue k := by
  obtain ⟨F,adm,cap,counts,net⟩ := grid_cut conn distinct rpos mpos hk
  have rounded := Poisson.mesh_rounding F (by omega : 0<k) adm cap
    (fun p => BlockSplit.boundedBlocks_of_count _ (counts p))
  calc
    _ = ((rank H:ℝ)^2/edgeCount H - (2*((rank H:ℝ)^2/edgeCount H)+8*Real.log k+4)/k)-2/k := by ring
    _ ≤ _ := (sub_le_sub_right net _).trans rounded

end
end DistinctCycleLengths.Mesh.Cutoff
