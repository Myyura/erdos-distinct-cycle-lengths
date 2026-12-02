module
public import DistinctCycleLengths.StationSequenceBudgets
public import DistinctCycleLengths.ExhaustionCutoff

/-! Quantitative assembly of Lemma 4.9. The bounded tree partition and
the single-station/background pieces enter through their actual output
families, while all limits are taken on the same source subsequence. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Filter MeasureTheory MetricFamily Mesh.Cutoff Exhaustion
open scoped Topology Classical

def SplitAt (d : Decorated) (V H k : ℕ) (ε δ c B : ℝ) : Prop :=
  ∃ O U : Family, O.Ready k δ c B ∧ O.cycles+U.cycles ≤ d.carrier.cycles ∧
    d.carrier.profit-(6/k)*(∑ i,((d.data.row i).atom.clipped V k:ℝ)*(d.carrier.model.law i).real Set.univ)
      -2*d.data.thresholds.high V ⌊ε*k⌋₊ ≤ O.profit+U.profit ∧
    U.cost ≤ d.data.backgroundTail ⌊δ*(k:ℝ)^2⌋₊ +
      2*d.data.thresholds.rank V ⌊δ*(k:ℝ)^2⌋₊ + 4*d.data.stationTail H

def FinitePacketSplit : Prop := ∀ δ c B : ℝ,0<δ → δ≤1 → 0<c → 0<B →
  ∃ ε : ℝ,0<ε ∧ ∀ᶠ k : ℕ in atTop, ∀ V H : ℕ,k≤V →
    2^H≤⌊ε*k⌋₊ → 2^H≤⌊δ*(k:ℝ)^2⌋₊ → ∀ d : Decorated, d.carrier.cycles≤volume → SplitAt d V H k ε δ c B

private theorem budget_scale {C δ θ : ℝ} (cp : 0<C) (dp : 0<δ) (tp : 0<θ) :
    ∃ η : ℝ,0<η ∧ 2*η≤θ ∧ ∀ᶠ k : ℕ in atTop,
      ∃ K : ℕ,2≤K ∧ K≤k ∧ (K:ℝ)^2≤δ*(k:ℝ)^2 ∧
        ∀ u : ℝ,0≤u → u≤7*η → C*u^((1:ℝ)/4)/K ≤ θ/(k:ℝ) := by
  obtain ⟨γ,a,gp,_,scale⟩ := second_scale (div_pos cp tp) dp
  let η := min (γ/7) (θ/2)
  have ep : 0<η := lt_min (by positivity) (by positivity)
  refine ⟨η,ep,by linarith only [show η≤θ/2 from min_le_right ..],?_⟩
  filter_upwards [scale] with k cut
  obtain ⟨K,ks,kk,sq,cost⟩ := cut
  refine ⟨K,ks,kk,sq,?_⟩
  intro u nonneg bounded
  have amount : u≤2*γ+4*a^2/δ := by
    have p : 0≤4*a^2/δ := by positivity
    linarith only [bounded,show η≤γ/7 from min_le_left ..,gp,p]
  have mul := mul_le_mul_of_nonneg_left (cost u nonneg amount) tp.le
  calc
    C*u^((1:ℝ)/4)/K = θ*((C/θ)*u^((1:ℝ)/4)/K) := by field_simp
    _ ≤ _ := mul
    _ = _ := by ring

/-- With rho chosen after the source subsequence, the leading loss
coefficient is independent of all three rank-test thresholds. -/
theorem packet_limit_uniform {C : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C) (geom : FinitePacketSplit)
    {M R : ℝ}
    (S : ℕ → Decorated) (tight : Tight S)
    (bud : ∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ δ c B : ℝ, 0<δ → 0<c → 0<B → ∀ ρ : ℝ, 0<ρ → ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∃ Y : Family,Y.Ready k δ c B ∧ Y.cycles≤(S (φ j)).carrier.cycles ∧
        (S (φ j)).carrier.profit-(6*(3*M+2*R+6)+ρ)/k ≤ Y.profit := by
  obtain ⟨φ,mφ,select⟩ := sequence_budgets S tight bud
  refine ⟨φ,mφ,?_⟩
  intro δ c B dp cp bp
  let d := min δ 1
  have dsp : 0<d := lt_min dp zero_lt_one
  have ds : d≤δ := min_le_left ..
  obtain ⟨ε,ep,split⟩ := geom d c B dsp (min_le_right ..) cp bp
  intro ρ rp
  let θ := ρ/3
  have tp : 0<θ := by dsimp [θ]; positivity
  obtain ⟨η,hp,price,schedule⟩ := budget_scale (C:=24*C+58) (by linarith) dsp tp
  obtain ⟨H,store⟩ := select ε d η ep dsp hp
  filter_upwards [schedule,store,split,eventually_gt_atTop 0] with k fee stock split kp
  obtain ⟨K,Kp,Kk,Ksq,charge⟩ := fee
  obtain ⟨V,kv,ph,qh,late⟩ := stock
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  filter_upwards [late] with j bounds
  let source := S (φ j)
  obtain ⟨O,U,ready,cycle,gain,mass⟩ := split V H kv ph qh source (bud _).1
  obtain ⟨clipped,high,low,_separated,rank,bg⟩ := bounds
  have ucap : U.cycles≤source.carrier.cycles := (Measure.le_add_left le_rfl).trans cycle
  have ucost : U.cost≤7*η := by linarith only [mass,low,rank,bg]
  obtain ⟨Z,_,_,count,sub,_,_,aff⟩ := U.cut cn cuts (ucap.trans (bud _).1) Kp (div_pos tp kpos)
  have test : Z.Ready k δ c B := ⟨fun i => (count i).trans (Nat.pow_le_pow_left Kk _),fun i =>
    Or.inl <| (show (Z.count i:ℝ)≤(K:ℝ)^2 by exact_mod_cast count i).trans
      (Ksq.trans (mul_le_mul_of_nonneg_right ds (sq_nonneg _)))⟩
  have readyO : O.Ready k δ c B := ⟨ready.1,fun i => (ready.2 i).imp_left
    (fun h => h.trans (mul_le_mul_of_nonneg_right ds (sq_nonneg _)))⟩
  obtain ⟨_,_,joined,profit⟩ := Family.join_bills O Z
  refine ⟨O.join Z,Family.join_ready _ _ readyO test,joined.le.trans ((add_le_add (le_refl O.cycles) sub).trans cycle),?_⟩
  rw [profit]
  have chargeU := charge _ U.cost_nonneg ucost
  have clip := mul_le_mul_of_nonneg_left clipped (show 0≤6/(k:ℝ) by positivity)
  have rare : 2*source.data.thresholds.high V ⌊ε*k⌋₊ ≤ θ/(k:ℝ) := by
    apply (le_div_iff₀ kpos).mpr
    linarith only [mul_le_mul_of_nonneg_left high.le (show (0:ℝ)≤2 by norm_num),price]
  have income : (6/(k:ℝ))*(3*M+2*R+6)+θ/k+θ/k+θ/k = (6*(3*M+2*R+6)+ρ)/k := by dsimp [θ]; ring
  rw [← income]
  change source.carrier.profit-_ ≤ _
  linarith only [gain,clip,rare,chargeU,aff]

theorem packet_limit {C : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C) (geom : FinitePacketSplit)
    {M R δ c B : ℝ} (dp : 0<δ) (cp : 0<c) (bp : 0<B)
    (S : ℕ → Decorated) (tight : Tight S)
    (bud : ∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ ρ : ℝ, 0<ρ → ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∃ Y : Family,Y.Ready k δ c B ∧ Y.cycles≤(S (φ j)).carrier.cycles ∧
        (S (φ j)).carrier.profit-(6*(3*M+2*R+6)+ρ)/k ≤ Y.profit := by
  obtain ⟨φ,mφ,all⟩ := packet_limit_uniform cn cuts geom S tight bud
  exact ⟨φ,mφ,all δ c B dp cp bp⟩

theorem packets_of_finite_split {C : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C)
    (geom : FinitePacketSplit) : Packets49 := by
  intro R M rp mp
  refine ⟨6*(3*M+2*R+6),by positivity,?_⟩
  intro δ c B dp cp bp S tight bud
  obtain ⟨φ,mφ,hold⟩ := packet_limit cn cuts geom dp cp bp S tight bud
  exact ⟨φ,mφ,hold 1 zero_lt_one⟩

end DistinctCycleLengths.Stations
