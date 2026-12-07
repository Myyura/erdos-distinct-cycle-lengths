module
public import DistinctCycleLengths.V2PrimitiveCompact
public import DistinctCycleLengths.V2PriceDilation
public import DistinctCycleLengths.PaperMeshTheorem

/-! An attained global price for the same coefficient as the simple-graph
limit. All finite duals, graph constraints, and limiting steps are proved. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Filter Set Finset MeasureTheory MetricFamily Mesh
open scoped Classical Topology
noncomputable section

/-- Theorem 5.6. The minimizing Borel representative covers every graph at
every positive edge vector and lies between zero and two everywhere. -/
theorem theorem_5_6 :
    ∃ p : ℝ → ℝ, IsCyclePrice p ∧ (∀ t, p t ≤ 2) ∧
      (∫ t in Ioi 0, p t) = sharpCoefficient^2 := by
  let K (i : ℕ) := i+1
  have kp (i) : 0 < K i := Nat.succ_pos _
  choose z hz hm ha using fun i => exists_bounded_optimal_slot_dual (kp i)
  let F (i : ℕ) := positivePrimitive (poissonPrice (K i) (z i))
  let P := sharpCoefficient^2
  let U (i : ℕ) := P+2/(K i : ℝ)
  have int (i) := poissonPrice_integral (kp i) (z i)
  have props (i) := positivePrimitive_estimates (poissonPrice_continuous _ (z i))
    (fun t ht => poissonPrice_bounds (fun j => ⟨(hz i).1 j,hm i j⟩) ht) (int i).1
  have bounds (i t) : 0 ≤ F i t ∧ F i t ≤ U i := by
    obtain ⟨lower,upper⟩ := (props i).2.2.2 t
    rw [(int i).2, ha i, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (kp i).ne')] at upper
    exact ⟨lower,upper.trans (add_le_add_left (meshValue_le_sharp (kp i)) _)⟩
  have bounded : ∃ u, ∀ i, U i ≤ u := by
    refine ⟨P+2,fun i => add_le_add_right ?_ _⟩
    exact div_le_self (by norm_num) (by exact_mod_cast kp i)
  have grow : Tendsto K atTop atTop := tendsto_add_atTop_nat 1
  have vanish : Tendsto (fun i => 2/(K i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grow)
  have cv : Tendsto U atTop (𝓝 P) := by simpa [U] using vanish.const_add P
  obtain ⟨f,hf,hzero,hmono,hlip,hbound⟩ := primitive_compactness bounds bounded cv
    (fun i => (props i).1) (fun i => (props i).2.1) (fun i => (props i).2.2.1)
  obtain ⟨meas,range⟩ := primitivePrice_bounds hlip hmono
  obtain ⟨integ,area⟩ := primitivePrice_area hlip hmono hzero hbound
  have price : IsCyclePrice (primitivePrice f) := by
    refine ⟨meas,fun t => (range t).1,integ,?_⟩
    intro m n G connected x hx
    apply primitivePrice_covers hlip G x hx
    intro d hd
    have hn : 0 < n := by
      simp only [connectedOn, decide_eq_true_eq] at connected
      obtain ⟨v,_⟩ := connected.1
      exact Nat.zero_lt_of_lt v.isLt
    have lim (t : ℝ) : Tendsto (fun i => rightCharge (F i) d t) (hyperfilter ℕ)
        (𝓝 (rightCharge f d t)) := ((hf (t+d*t)).sub (hf t)).div_const _
    apply ge_of_tendsto (tendsto_finsetSum _ (fun c _ => lim (lengthOn c x)))
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop (cycles G).card)] with i hi
    have enough : (cycles G).card ≤ K i ^ 2 := by dsimp [K]; nlinarith only [hi, Nat.zero_le (i*i)]
    exact poissonPrice_dilation_cover (kp i) hn G
      (BlockSplit.boundedBlocks_of_count G enough) x hx (hz i) hd
  exact ⟨_,price,fun t => (range t).2,le_antisymm area (lemma_5_3 price)⟩

/-- Revised Theorem 1.3, including an explicit bounded minimizer, both
packing suprema, and both effective mesh inequalities with their rate. -/
theorem theorem_1_3 :
    (IsLUB packingProfits (sharpCoefficient^2) ∧ IsLUB packingRatios (sharpCoefficient^2)) ∧
    IsLeast {a : ℝ | ∃ p, IsCyclePrice p ∧ a = ∫ t in Ioi 0, p t} (sharpCoefficient^2) ∧
    (∃ p : ℝ → ℝ, IsCyclePrice p ∧ (∀ t, p t ≤ 2) ∧ (∫ t in Ioi 0, p t) = sharpCoefficient^2) ∧
    Paper.effectiveApproximation := by
  obtain ⟨p,hp,range,area⟩ := theorem_5_6
  refine ⟨proposition_5_1,⟨⟨p,hp,area.symm⟩,?_⟩,⟨p,hp,range,area⟩,DistinctCycleLengths.theorem_1_3⟩
  rintro _ ⟨q,hq,rfl⟩
  exact lemma_5_3 hq

end
end DistinctCycleLengths.V2
