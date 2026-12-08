module
public import DistinctCycleLengths.StructureCentroidPaths

/-! Linear budgets, with explicit constants, for a balanced parallel
centre and for the positive-rank networks of a bounded-rank centre. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.EarCount MetricTrees
open scoped Classical
noncomputable section

variable {I X : Type*} {B W : I→Type*} [Fintype I] [DecidableEq X] [∀i,Fintype (B i)] [∀i,DecidableEq (W i)]
variable (g : I→X×X) (N : (i:I)→B i→External (W i)×External (W i))

omit [Fintype I] in
theorem two_poles_cycle {x y : X} (ne : x≠y) (ends : ∀i,g i=(x,y) ∨ g i=(y,x)) {i j : I} (diff : i≠j) :
    Cycle g {i,j} := by
  constructor
  · refine ⟨⟨i,mem_insert_self ..⟩,?_⟩
    intro c ok a _ b _
    have matchColor : c x=c y := by rcases ends i with l|l <;> simpa [l,eq_comm] using ok i (mem_insert_self ..)
    rcases ends a with l|l <;> rcases ends b with r|r <;> simp [l,r,matchColor]
  · intro z
    rcases ends i with l|l <;> rcases ends j with r|r <;>
      by_cases h : x=z <;> by_cases k : y=z <;> simp_all [degree]

omit [Fintype I] in
theorem terminal_path_upper [∀i,Fintype (W i)] (whole : ∀i,Whole (N i)) (i : I) :
    (terminalPaths N i).card ≤ 2^(Fintype.card (B i)+1-Fintype.card (External (W i))) := by
  let e := Fintype.equivFin (B i)
  let j := Fintype.equivFin (External (W i))
  let G := labelled e j (N i)
  let r := terminalPaths N i
  let P := pathSets G (j (.inl false)) (j (.inl true))
  let equiv : ↥r ≃ ↥P := e.finsetCongr.subtypeEquiv (fun s => by
    change s ∈ r ↔ s.map e.toEmbedding ∈ P
    simp [r,P,terminalPaths,pathSets,G,path_relabel])
  have same : r.card=P.card := by simpa using Fintype.card_congr equiv
  have conn : spans G univ := by
    have h : connectedOn G univ univ = true := (cut_relabel e j (N i) univ).mpr (by simpa [Whole] using whole i)
    simpa [spans] using (cut_iff_vertex G univ).mp h
  change r.card≤_
  rw [same]
  exact Stations.terminal_paths_le_pow G conn _ _

theorem bounded_center_linear [∀i,Fintype (W i)] (whole : ∀i,Whole (N i)) (r : I→ℕ)
    (child : ∀i,r i=Fintype.card (B i)+1-Fintype.card (External (W i))) (s S b : ℕ)
    (total : b=s+∑i,r i) (half : ∀i,2*r i≤b) (lower : ∀i,r i+1≤(terminalPaths N i).card)
    (pair : ∀i j : I,i≠j → 1≤(cyclePairs g i j).card) {κ : ℝ} (kp : 0≤κ) (sb : s≤S)
    (quad : ((allCycles (expand g N)).card:ℝ) ≤ κ*(b:ℝ)^2) :
    ((∑ i ∈ univ.filter (fun i => 0<r i),(terminalPaths N i).card:ℕ):ℝ) ≤
      (12*κ+(2^(6*S):ℕ))*(b:ℝ) := by
  let p (i) := (terminalPaths N i).card
  let T := univ.filter (fun i => 0<r i)
  by_cases large : 6*s≤b ∧ 0<b
  · have pay : (b:ℝ)*(∑ i∈T,p i:ℕ)≤12*((allCycles (expand g N)).card:ℝ) := by
      exact_mod_cast bounded_core_path_budget g N r s b total half lower pair large.1
    have cap := pay.trans (mul_le_mul_of_nonneg_left quad (by norm_num : (0:ℝ)≤12))
    have pos : (0:ℝ)<b := Nat.cast_pos.mpr large.2
    have scalar : (∑ i∈T,p i:ℕ) ≤ (12*κ)*(b:ℝ) := by
      apply (mul_le_mul_iff_right₀ pos).mp
      nlinarith only [cap]
    change ((∑ i∈T,p i:ℕ):ℝ) ≤ _
    exact scalar.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) pos.le)
  · have ub : b≤6*S := by omega
    have per (i) : (if 0<r i then p i else 0) ≤ 2^(6*S)*r i := by
      split
      · next high =>
          have ri : r i≤b := by have := half i; omega
          have up := terminal_path_upper N whole i
          rw [←child i] at up
          exact (up.trans (Nat.pow_le_pow_right (by decide) (ri.trans ub))).trans (Nat.le_mul_of_pos_right _ high)
      · exact Nat.zero_le _
    have bound := sum_le_sum (s:=univ) (fun i _ => per i)
    rw [← sum_filter,←mul_sum] at bound
    have le := bound.trans (Nat.mul_le_mul_left _ (show (∑i,r i)≤b by omega))
    have cast : ((∑ i∈T,p i:ℕ):ℝ) ≤ ((2^(6*S):ℕ):ℝ)*(b:ℝ) := by exact_mod_cast le
    exact cast.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _))

end
end DistinctCycleLengths.Structure
