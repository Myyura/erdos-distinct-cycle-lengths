module

public import DistinctCycleLengths.ExhaustionSelection

/-! Lemma 4.10. The packed tight part is discarded after the test. Its
original law is joined to the structural replacement of the high-rank
part, which keeps the same global budgets at the next step. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Filter MeasureTheory Mesh Mesh.Cutoff
open scoped Classical Topology
noncomputable section

theorem exhaustion_step_sources {C R M δ c B γ a A₂ : ℝ} {m : ℕ} (s : Invariant R M γ m)
    (cn : 0≤C) (cuts : WholeBalancedCuts C) (structureLemma : Structure46)
    (ap : 0<a) (dp : 0<δ) (scale : ∀ᶠ k : ℕ in atTop,Secondary C δ a γ k)
    (pack : PackingAt R M A₂ δ c B) (bad : ℕ→ℕ) (strict : StrictMono bad)
    (fail : ∀ i,¬RateMesh (bad i) (firstAllowance C M+A₂+6) δ c B) :
    ∃ nextStage : Invariant R M γ (m+1), ∃ index source : ℕ→ℕ,
      StrictMono index ∧ StrictMono source ∧
      (∀ j,¬RateMesh (bad (index j)) (firstAllowance C M+A₂+6) δ c B) ∧
      ∃ added : ℕ→Decorated, ∀ j,nextStage.saved j=(s.saved (source j)).join (added j) := by
  let z := (select_trials s cn cuts ap dp scale pack bad strict fail).some
  let trial j := z.outcome j
  let source j := s.remainder (z.source j)
  let prev j := (s.saved (z.source j)).carrier
  let X j := (trial j).high
  have rr (j) := (trial j).rank
  have cc (j) := (trial j).cost
  have cap (j) := (trial j).cap
  have input (j) : (X j).Blocks ∧ (X j).cycles≤volume ∧ (X j).rank≤R ∧ (X j).cost≤M ∧
      ∀ i,((X j).count i:ℝ) ≤ (1/a^2)*((X j).blockRank i:ℝ)^2 := by
    have r := s.rank (z.source j)
    have m := s.cost (z.source j)
    refine ⟨(trial j).highBlock,(Measure.le_add_right le_rfl).trans ((cap j).trans ((Measure.le_add_left le_rfl).trans (s.cap (z.source j)))),?_,?_,(trial j).highCycles⟩
    · change (trial j).high.rank≤R
      linarith only [rr j,r,(prev j).rank_nonneg,(trial j).rest.rank_nonneg]
    · change (trial j).high.cost≤M
      linarith only [cc j,m,(prev j).cost_nonneg,(trial j).rest.cost_nonneg]
  obtain ⟨ψ,ψmono,D,dtight,bd,vanish⟩ := structureLemma (1/a^2) R M (by positivity) X input
  let seq := z.source ∘ ψ
  let sub := z.index ∘ ψ
  let saved j := (s.saved (seq j)).join (D j)
  let rest j := (trial (ψ j)).rest
  have smono : StrictMono seq := z.source_mono.comp ψmono
  have imono : StrictMono sub := z.index_mono.comp ψmono
  have shrink (j) := bd j
  have sums (j) := Family.join_bills (s.saved (seq j)).carrier (D j).carrier
  refine ⟨⟨saved,rest,(s.tight.comp smono.tendsto_atTop).join dtight,(fun j => (trial (ψ j)).restBlock),?_,?_,?_,?_,?_⟩,
    sub,seq,imono,smono,(fun j => fail (sub j)),D,fun _ => rfl⟩
  · intro j
    change ((s.saved (seq j)).carrier.join (D j).carrier).cycles + (trial (ψ j)).rest.cycles ≤ volume
    rw [(sums j).2.2.1,add_assoc]
    apply le_trans _ (s.cap (seq j))
    apply add_le_add_right
    exact (add_le_add_left (shrink j).1 _).trans (cap (ψ j))
  · intro j
    change ((s.saved (seq j)).carrier.join (D j).carrier).rank + (trial (ψ j)).rest.rank ≤ R
    rw [(sums j).1,add_assoc]
    exact (add_le_add_right ((add_le_add_left (shrink j).2.1 _).trans (rr (ψ j))) _).trans (s.rank (seq j))
  · intro j
    change ((s.saved (seq j)).carrier.join (D j).carrier).cost + (trial (ψ j)).rest.cost ≤ M
    rw [(sums j).2.1,add_assoc]
    exact (add_le_add_right ((add_le_add_left (shrink j).2.2 _).trans (cc (ψ j))) _).trans (s.cost (seq j))
  · intro x hx
    let ε := (sharpCoefficient^2-x)/4
    have ep : 0<ε := div_pos (sub_pos.mpr hx) (by norm_num)
    have orig := smono.tendsto_atTop.eventually (s.near _ (sub_lt_self _ ep))
    have grow := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ((strict.comp imono).tendsto_atTop)
    have pay : Tendsto (fun j => firstAllowance C M/(bad (sub j):ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grow
    filter_upwards [orig,pay.eventually_lt_const ep,vanish ε ep] with j near small lost
    have gain := (trial (ψ j)).profit
    have cm := (shrink j).2.2
    change (X (ψ j)).rank-(D j).carrier.rank≤ε at lost
    have replaced : (X (ψ j)).profit-2*ε ≤ (D j).carrier.profit := by
      dsimp only [Family.profit]; linarith only [lost,cm]
    change sharpCoefficient^2-ε < (s.saved (seq j)).carrier.profit+(s.remainder (seq j)).profit at near
    change (s.remainder (seq j)).profit-firstAllowance C M/(bad (sub j):ℝ) ≤ (X (ψ j)).profit+(rest j).profit at gain
    change x < ((s.saved (seq j)).carrier.join (D j).carrier).profit+(rest j).profit
    rw [(sums j).2.2.2]
    dsimp only [ε] at near lost replaced small
    linarith only [near,replaced,small,gain]
  · intro ε ep
    filter_upwards [smono.tendsto_atTop.eventually (s.residual ε ep)] with j previous
    have used := (trial (ψ j)).mass
    have all := rr (ψ j)
    change γ < (X (ψ j)).rank at used
    change (X (ψ j)).rank+(rest j).rank ≤ (s.remainder (seq j)).rank at all
    change (s.remainder (seq j)).rank ≤ R-(m:ℝ)*γ+ε at previous
    push_cast; linarith only [all,previous,used]

end
theorem exhaustion_step {C R M δ c B γ a A₂ : ℝ} {m : ℕ} (s : Invariant R M γ m)
    (cn : 0≤C) (cuts : WholeBalancedCuts C) (structureLemma : Structure46)
    (ap : 0<a) (dp : 0<δ) (scale : ∀ᶠ k : ℕ in atTop,Secondary C δ a γ k)
    (pack : PackingAt R M A₂ δ c B) (bad : ℕ→ℕ) (strict : StrictMono bad)
    (fail : ∀ i,¬RateMesh (bad i) (firstAllowance C M+A₂+6) δ c B) :
    ∃ _nextStage : Invariant R M γ (m+1), ∃ sub : ℕ→ℕ, StrictMono sub ∧
      ∀ i,¬RateMesh (bad (sub i)) (firstAllowance C M+A₂+6) δ c B := by
  obtain ⟨t,i,_,mono,_,bad',_⟩ := exhaustion_step_sources s cn cuts structureLemma ap dp scale pack bad strict fail
  exact ⟨t,i,mono,bad'⟩

end DistinctCycleLengths.Exhaustion
