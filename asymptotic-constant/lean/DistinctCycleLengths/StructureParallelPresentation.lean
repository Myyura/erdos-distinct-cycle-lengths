module
public import DistinctCycleLengths.StructureParallelCentreModel
public import DistinctCycleLengths.StructureLabelledStation

/-! A balanced parallel presentation of an actual input block. The
terminal-path charge is linear in the original rank under its quadratic
cycle bound, with no dependence on the number of branches. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Stations
open scoped Classical
noncomputable section
structure ParallelPresentation {m n : ℕ} (G : Edges m n) where
  J : Type
  [idxFin : Fintype J]
  B : J→Type
  W : J→Type
  [edgeFin : ∀i,Fintype (B i)]
  [privFin : ∀i,Fintype (W i)]
  poles : J→Bool×Bool
  polesNe : ∀i,(poles i).1≠(poles i).2
  net : (i:J) → B i → External (W i)×External (W i)
  iso : EndpointIso (expand poles net) G
  whole : ∀i,Whole (net i)
  closed : ∀i,BiconnectedOn (markedClosure (net i) (.inl false) (.inl true)) univ univ
  noloop : ∀i e,(net i e).1≠(net i e).2
  balanced : ∀i,2*labelledRank (net i) ≤ labelledRank G-1
attribute [instance] ParallelPresentation.idxFin ParallelPresentation.edgeFin ParallelPresentation.privFin

namespace ParallelPresentation
variable {m n : ℕ} {G : Edges m n} (P : ParallelPresentation G)

theorem rank_count (big : 3≤m+1-n) :
    (∑i,((Fintype.card (P.B i)+1-Fintype.card (External (P.W i)))+1)) = (m+1-n)+1 := by
  let b := m+1-n
  have raw := P.iso.rank_eq
  rw [rank_expansion,labelled_source_rank big] at raw
  have base : labelledRank P.poles = (Fintype.card P.J:ℤ)-1 := by simp [labelledRank];ring
  rw [base] at raw
  have v (i) := netrank_nat (P.net i) (P.whole i)
  simp_rw [← v] at raw
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  zify
  linarith only [raw]

theorem path_budget (big : 3≤m+1-n) :
    ((m+1-n)+1)*(∑i,(terminalPaths P.net i).card) ≤ 4*(cycles G).card := by
  let r i := Fintype.card (P.B i)+1-Fintype.card (External (P.W i))
  have cap (i) : 2*(r i+1)≤(m+1-n)+1 := by
    have h := P.balanced i
    rw [labelled_source_rank big,←netrank_nat (P.net i) (P.whole i)] at h
    dsimp [r];omega
  have low (i) : r i+1≤(terminalPaths P.net i).card :=
    network_terminal_count (P.net i) (by simp) (P.whole i) (P.noloop i) (P.closed i)
  have ends (i) : P.poles i=(false,true) ∨ P.poles i=(true,false) := by
    have ne := P.polesNe i
    revert ne
    generalize P.poles i = z
    rcases z with ⟨a,b⟩; cases a <;> cases b <;> simp
  have pair (i j:P.J) (ne:i≠j) := two_poles_cycle P.poles (by decide :false≠true) ends ne
  exact (parallel_path_budget P.poles P.net _ pair r (P.rank_count big) cap low).trans
    (Nat.mul_le_mul_left 4 (output_cycle_count P.iso))

theorem path_linear {κ : ℝ} (big : 3≤m+1-n) (quad : ((cycles G).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2) :
    ((∑ i,(terminalPaths P.net i).card:ℕ):ℝ) ≤ 4*κ*((m+1-n:ℕ):ℝ) := by
  let b := m+1-n
  let t := ∑ i,(terminalPaths P.net i).card
  have count : ((b:ℝ)+1)*(t:ℝ) ≤ 4*((cycles G).card:ℝ) := by exact_mod_cast P.path_budget big
  have pos : (0:ℝ)<b := Nat.cast_pos.mpr (by dsimp [b];omega)
  have cost := count.trans (mul_le_mul_of_nonneg_left quad (by norm_num : (0:ℝ)≤4))
  apply (mul_le_mul_iff_right₀ pos).mp
  change (b:ℝ)*(t:ℝ) ≤ (b:ℝ)*(4*κ*(b:ℝ))
  change _ ≤ 4*(κ*(b:ℝ)^2) at cost
  nlinarith only [cost,Nat.cast_nonneg (α:=ℝ) t]

end ParallelPresentation
end
end DistinctCycleLengths.Structure
