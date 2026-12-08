module

public import DistinctCycleLengths.ExhaustionStep

/-! Cofinal bad mesh indices would yield successively smaller remainder
ranks with one uniform decrement. Once this exceeds the initial rank
budget, nonnegativity gives the contradiction of Lemma 4.10. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open MeasureTheory Filter Mesh Mesh.Cutoff
open scoped Classical Topology
noncomputable section

theorem uniform_meshes_of_balanced_structure_packets {C : ℝ} (cn : 0≤C)
    (cuts : WholeBalancedCuts C) (structureLemma : Structure46) (packets : Packets49) :
    UniformRateMeshes := by
  obtain ⟨A₂,hn,supply⟩ := packets 8 16 (by norm_num) (by norm_num)
  let A := firstAllowance C 16+A₂+6
  have positive : 0<A := by dsimp [A,firstAllowance]; positivity
  refine ⟨A,positive,?_⟩
  intro δ c B dp cp bp
  obtain ⟨γ,a,gp,ap,scale⟩ := second_scale (C:=24*C+58) (by positivity) dp
  have pack : PackingAt 8 16 A₂ δ c B := supply δ c B dp cp bp
  by_contra no
  have many (_j b : ℕ) : ∃ k≥b,¬RateMesh k A δ c B := by
    by_contra! h
    exact no (eventually_atTop.mpr ⟨b,h⟩)
  obtain ⟨seq,mono,bad⟩ := geometric_selection (fun _ k => ¬RateMesh k A δ c B) many
  have produce (m : ℕ) : Nonempty (Invariant 8 16 γ m) := by
    induction m with
    | zero => exact initial_invariant γ
    | succ m ih =>
      obtain ⟨s⟩ := ih
      obtain ⟨t,_⟩ := exhaustion_step s cn cuts structureLemma ap dp scale pack seq mono bad
      exact ⟨t⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (8/γ)
  exact invariant_impossible (produce m).some ((div_lt_iff₀ gp).mp hm)

end
end DistinctCycleLengths.Exhaustion
