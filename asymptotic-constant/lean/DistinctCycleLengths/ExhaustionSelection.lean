module

public import DistinctCycleLengths.ExhaustionInvariant
public import DistinctCycleLengths.ExhaustionExtract

/-! Pairing late sources with bad mesh indices. The mesh subsequence is a
tail of the given strictly increasing sequence. Source indices are chosen
strictly increasing after each individual packing threshold is known. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Filter MeasureTheory MetricFamily Mesh Mesh.Cutoff
open scoped Classical Topology
noncomputable section

theorem geometric_selection (P : ℕ→ℕ→Prop) (many : ∀ j b, ∃ t≥b,P j t) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∀ j,P j (φ j) := by
  choose next lower ok using many
  let φ : ℕ→ℕ := fun j => Nat.rec (next 0 0) (fun i prev => next (i+1) (prev+1)) j
  have init : φ 0=next 0 0 := rfl
  have succ (i) : φ (i+1)=next (i+1) (φ i+1) := rfl
  refine ⟨φ,strictMono_nat_of_lt_succ (fun i => by rw [succ]; exact lower ..),?_⟩
  rintro (_|j)
  · rw [init]; exact ok ..
  · rw [succ]; exact ok ..

def PackingAt (R M A₂ δ c B : ℝ) := ∀ S : ℕ→Decorated,Tight S →
    (∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) →
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    ∃ H : Family,H.Ready k δ c B ∧ H.cycles≤(S (φ j)).carrier.cycles ∧
      (S (φ j)).carrier.profit-(A₂+1)/k ≤ H.profit

def Secondary (C δ a γ : ℝ) (k : ℕ) := ∃ K : ℕ,2≤K ∧ K≤k ∧ (K:ℝ)^2≤δ*(k:ℝ)^2 ∧
  ∀ u : ℝ,0≤u → u≤2*γ+4*a^2/δ → (24*C+58)*u^((1:ℝ)/4)/K ≤ 1/(k:ℝ)

structure Trials {R M γ : ℝ} {m : ℕ} (s : Invariant R M γ m) (C a : ℝ) (bad : ℕ→ℕ) where
  source : ℕ→ℕ
  source_mono : StrictMono source
  index : ℕ→ℕ
  index_mono : StrictMono index
  outcome : ∀ j, Extraction (s.remainder (source j)) a γ (firstAllowance C M/bad (index j))

theorem select_trials {C R M δ c B γ a A₂ : ℝ} {m : ℕ} (s : Invariant R M γ m)
    (cn : 0≤C) (cuts : WholeBalancedCuts C) (ap : 0<a) (dp : 0<δ)
    (scale : ∀ᶠ k : ℕ in atTop,Secondary C δ a γ k) (pack : PackingAt R M A₂ δ c B)
    (bad : ℕ→ℕ) (strict : StrictMono bad) (fail : ∀ i,¬RateMesh (bad i) (firstAllowance C M+A₂+6) δ c B) :
    Nonempty (Trials s C a bad) := by
  have bounded (j) : (s.saved j).carrier.cycles≤volume ∧ (s.saved j).carrier.rank≤R ∧ (s.saved j).carrier.cost≤M := by
    refine ⟨(Measure.le_add_right le_rfl).trans (s.cap j),?_,?_⟩
    · linarith only [s.rank j,(s.remainder j).rank_nonneg]
    · linarith only [s.cost j,(s.remainder j).cost_nonneg]
  obtain ⟨φ,mono,schedule⟩ := pack s.saved s.tight bounded
  obtain ⟨N,enough⟩ := eventually_atTop.mp (strict.tendsto_atTop.eventually (scale.and schedule))
  let index (j : ℕ) := N+j
  have inc : StrictMono index := fun _ _ le => Nat.add_lt_add_left le _
  let k j := bad (index j)
  have sk (j) := enough (index j) (by dsimp [index]; omega)
  have kn (j) : 0<k j := by obtain ⟨K,h,hh,_⟩ := (sk j).1; dsimp [k]; omega
  let use (j t : ℕ) := sharpCoefficient^2-1/(k j:ℝ) ≤ (s.saved (φ t)).carrier.profit+(s.remainder (φ t)).profit ∧
    ∃ H : Family,H.Ready (k j) δ c B ∧ H.cycles≤(s.saved (φ t)).carrier.cycles ∧
      (s.saved (φ t)).carrier.profit-(A₂+1)/(k j:ℝ) ≤ H.profit
  have late (j) : ∀ᶠ t : ℕ in atTop,use j t := by
    have h := s.near _ (sub_lt_self _ (one_div_pos.mpr (Nat.cast_pos.mpr (kn j))))
    filter_upwards [mono.tendsto_atTop.eventually h,(sk j).2] with t a b
    exact ⟨a.le,b⟩
  obtain ⟨ψ,ψmono,hit⟩ := geometric_selection use (fun j b => ((eventually_ge_atTop b).and (late j)).exists)
  refine ⟨⟨φ ∘ ψ,mono.comp ψmono,index,inc,?_⟩⟩
  intro j
  apply Classical.choice
  obtain ⟨near,H,ready,sub,good⟩ := hit j
  obtain ⟨K,Kp,Kk,small,price⟩ := (sk j).1
  have fee : (s.remainder (φ (ψ j))).cost ≤ M := by linarith only [s.cost (φ (ψ j)),(s.saved (φ (ψ j))).carrier.cost_nonneg]
  exact (forced_extraction cn cuts ap dp Kp Kk small price _ _ H (s.cap (φ (ψ j))) fee near ready sub good (fail (index j)))

end
end DistinctCycleLengths.Exhaustion
