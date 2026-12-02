module

public import DistinctCycleLengths.ExhaustionCutoff

/-! The high-rank remainder and the second cutoff. When the high-rank
part has rank at most γ, the complete remainder already admits a packing
passing the matching rank test at total extra loss 2/k. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Finset MeasureTheory MetricFamily Mesh Mesh.Cutoff
open scoped Classical
noncomputable section

structure Split (F : Family) where
  high : Family
  rest : Family
  rank : high.rank+rest.rank=F.rank
  cost : high.cost+rest.cost=F.cost
  cycles : high.cycles+rest.cycles=F.cycles
  profit : high.profit+rest.profit=F.profit

def splitAt (F : Family) (s : Finset (Fin F.size)) : Split F :=
  let h := F.partition s
  ⟨F.pick s,F.pick (univ \ s),h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem heavy_split (F : Family) (blocks : F.Blocks) (aff : F.Affordable) (cap : F.cycles≤volume)
    {k K : ℕ} (kp : 0<k) (Kp : 2≤K) (Kk : K≤k) (bound : ∀ i,F.count i≤k^2)
    {a γ δ c B C : ℝ} (ap : 0<a) (dp : 0<δ) (cn : 0≤C) (parts : WholeBalancedCuts C)
    (small : (K:ℝ)^2 ≤ δ*(k:ℝ)^2)
    (price : ∀ u : ℝ,0≤u → u≤2*γ+4*a^2/δ → (24*C+58)*u^((1:ℝ)/4)/K ≤ 1/(k:ℝ)) :
    ∃ Z : Split F,Z.high.Blocks ∧ Z.rest.Blocks ∧
      (∀ i,(Z.high.count i:ℝ) ≤ (1/a^2)*(Z.high.blockRank i:ℝ)^2) ∧
      (Z.high.rank ≤ γ → ∃ H:Family,H.Ready k δ c B ∧ H.cycles≤F.cycles ∧ F.profit-2/k≤H.profit) := by
  let s := univ.filter (fun i => a*k≤(F.blockRank i:ℝ))
  let Z := splitAt F s
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have keep (i : Fin Z.high.size) : a*k≤(Z.high.blockRank i:ℝ) :=
    (mem_filter.mp (F.label s i).property).2
  have light (i : Fin Z.rest.size) : (Z.rest.blockRank i:ℝ)<a*k := by
    let p := F.label (univ \ s) i
    have no := (mem_sdiff.mp p.property).2
    exact lt_of_not_ge (fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩))
  have bh : Z.high.Blocks := F.pick_blocks blocks s
  have br : Z.rest.Blocks := F.pick_blocks blocks _
  refine ⟨Z,bh,br,?_,?_⟩
  · intro i
    have cnt : Z.high.count i ≤ k^2 := bound (F.label s i).val
    have low := pow_le_pow_left₀ (mul_nonneg ap.le kr.le) (keep i) 2
    have q : (Z.high.count i:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast cnt
    calc
      _ ≤ (k:ℝ)^2 := q
      _ ≤ (Z.high.blockRank i:ℝ)^2/a^2 := (le_div_iff₀ (sq_pos_of_pos ap)).mpr (by nlinarith only [low])
      _ = _ := by ring
  · intro mass
    let V := Z.rest
    let t := univ.filter (fun i => δ*(k:ℝ)^2 < (V.count i:ℝ))
    let Y := splitAt V t
    have aa : Z.high.Affordable := F.pick_affordable aff s
    have av : V.Affordable := F.pick_affordable aff _
    have ca : Z.high.cost ≤ 2*γ := (Family.affordable_cost _ aa).trans (by linarith only [mass])
    have vcap : V.cycles ≤ F.cycles := Z.cycles ▸ Measure.le_add_left le_rfl
    have ycap : Y.high.cycles ≤ V.cycles := Y.cycles ▸ Measure.le_add_right le_rfl
    have rich (i : Fin Y.high.size) : δ*(k:ℝ)^2 < (Y.high.count i:ℝ) := (mem_filter.mp (V.label t i).property).2
    have yc : Y.high.cost ≤ 4*a^2/δ := Family.small_cost_bound _ dp ap kp (V.pick_affordable av t)
      (ycap.trans (vcap.trans cap)) (fun i => light (V.label t i).val) rich
    let P := Z.high.join Y.high
    obtain ⟨_,pc,pMeasure,pProfit⟩ := Family.join_bills Z.high Y.high
    have merged : P.cycles+Y.rest.cycles=F.cycles := by rw [pMeasure,add_assoc,Y.cycles]; exact Z.cycles
    have pcap : P.cycles≤F.cycles := merged ▸ Measure.le_add_right le_rfl
    obtain ⟨H,_,_,count,dom,_,_,gain⟩ := P.cut cn parts (pcap.trans cap) Kp (one_div_pos.mpr kr)
    have co : P.cost≤2*γ+4*a^2/δ := pc ▸ add_le_add ca yc
    have spend := price P.cost P.cost_nonneg co
    have cheapReady : H.Ready k δ c B := ⟨fun i => (count i).trans (Nat.pow_le_pow_left Kk _),fun i => Or.inl <|
      (show (H.count i:ℝ) ≤ (K:ℝ)^2 by exact_mod_cast count i).trans small⟩
    have other : Y.rest.Ready k δ c B := by
      constructor
      · intro i; exact bound (F.label (univ \ s) (V.label (univ \ t) i).val).val
      · intro i; left
        let q := V.label (univ \ t) i
        have no := (mem_sdiff.mp q.property).2
        exact le_of_not_gt (fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨_,_,out,net⟩ := Family.join_bills H Y.rest
    refine ⟨H.join Y.rest,H.join_ready _ cheapReady other,?_,?_⟩
    · rw [out,← merged]; exact add_le_add_left dom _
    · rw [net,← Z.profit]
      change _ ≤ _ at gain
      have y := Y.profit
      change P.profit = Z.high.profit+Y.high.profit at pProfit
      change Y.high.profit+Y.rest.profit=Z.rest.profit at y
      rw [pProfit] at gain
      simp only [div_eq_mul_inv,one_mul] at gain spend ⊢
      linarith only [gain,spend,y]

end
end DistinctCycleLengths.Exhaustion
