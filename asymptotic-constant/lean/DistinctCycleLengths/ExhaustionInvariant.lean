module

public import DistinctCycleLengths.ExhaustionInterfaces
public import DistinctCycleLengths.ExhaustionExtract

/-! The paper's exhaustion invariant on actual finite Borel families.
A cofinal sequence indexes the paired sources. The final clause is the
eventual-upper-bound formulation of the remainder-rank limsup. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Finset MeasureTheory MetricFamily Mesh Filter
open scoped Classical Topology
noncomputable section

structure Invariant (R M γ : ℝ) (m : ℕ) where
  saved : ℕ → Decorated
  remainder : ℕ → Family
  tight : Tight saved
  blocks : ∀ i,(remainder i).Blocks
  cap : ∀ i,(saved i).carrier.cycles+(remainder i).cycles≤volume
  rank : ∀ i,(saved i).carrier.rank+(remainder i).rank≤R
  cost : ∀ i,(saved i).carrier.cost+(remainder i).cost≤M
  near : ∀ a<sharpCoefficient^2,∀ᶠ i : ℕ in atTop,a < (saved i).carrier.profit+(remainder i).profit
  residual : ∀ ε : ℝ,0<ε → ∀ᶠ t : ℕ in atTop,(remainder t).rank ≤ R-(m:ℝ)*γ+ε

def emptyFamily : Family :=
  ⟨0,⟨fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,fun _ => 0⟩,fun i => Fin.elim0 i⟩
def emptyDecorated : Decorated := ⟨emptyFamily,⟨fun i => Fin.elim0 i⟩⟩

theorem empty_values : emptyFamily.rank=0 ∧ emptyFamily.cost=0 ∧ emptyFamily.cycles=0 ∧ emptyFamily.profit=0 := by
  have r : emptyFamily.rank=0 := Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  have m : emptyFamily.cost=0 := Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  have c : emptyFamily.cycles=0 := Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  exact ⟨r,m,c,by simp [Family.profit,r,m]⟩

theorem initial_invariant (γ : ℝ) : Nonempty (Invariant 8 16 γ 0) := by
  obtain ⟨S,budgets,close⟩ := exhaustion_initial_sources
  let rem (j) : Family := ⟨(S j).count,(S j).model,(S j).admissible⟩
  obtain ⟨r,m,c,p⟩ := empty_values
  have cp : sharpCoefficient^2≤4 := by nlinarith only [pow_le_pow_left₀ coefficient_bounds.1 coefficient_bounds.2 2]
  have rb (j) : (rem j).rank≤8 := (budgets j).1.trans (by linarith only [cp])
  refine ⟨⟨fun _ => emptyDecorated,rem,?_,fun i => (S i).blocks,?_,?_,?_,?_,?_⟩⟩
  · intro ε ep
    exact ⟨0,fun h _ => .of_forall fun _ => by
      exact ⟨(Finset.sum_eq_zero (fun i _ => Fin.elim0 i)).le.trans ep.le,
        (Finset.sum_eq_zero (fun i _ => Fin.elim0 i)).le.trans ep.le⟩⟩
  · intro i; change emptyFamily.cycles+(rem i).cycles≤_; rw [c,zero_add]; exact (S i).capacity
  · intro i; change emptyFamily.rank+(rem i).rank≤_; rw [r,zero_add]; exact rb i
  · intro i; change emptyFamily.cost+(rem i).cost≤_; rw [m,zero_add]
    exact (budgets i).2.trans (by linarith only [cp])
  · intro a ha; filter_upwards [close a ha] with j h
    change _ < emptyFamily.profit+(rem j).profit; rw [p,zero_add]; exact h
  · intro ε ep; exact .of_forall fun j => by simpa using (rb j).trans (le_add_of_nonneg_right ep.le)

theorem invariant_impossible {R M γ : ℝ} {m : ℕ} (stage : Invariant R M γ m) (over : R < m*γ) : False := by
  have positive := sub_pos.mpr over
  obtain ⟨j,hj⟩ := (stage.residual _ (half_pos positive)).exists
  linarith only [hj,(stage.remainder j).rank_nonneg,over]

end
end DistinctCycleLengths.Exhaustion
