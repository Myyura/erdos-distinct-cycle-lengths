module
public import DistinctCycleLengths.StationRowAssembly
public import DistinctCycleLengths.StationPieceLaw

/-! Passing a ready family through its actual cyclic blocks and restricting
to affordable lengths preserves the binary test and increases total profit. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset MeasureTheory Mesh Mesh.Subdivision Mesh.Cutoff Mesh.BlockSplit MetricFamily Exhaustion
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem normalized_ready (F : Family) {k : ℕ} {δ c B : ℝ} (ready : F.Ready k δ c B) :
    ∃ Y : Family,Y.Blocks ∧ Y.Affordable ∧ Y.Ready k δ c B ∧ Y.cycles≤F.cycles ∧ F.profit≤Y.profit := by
  have row (i : Fin F.size) :
      ∃ Y : Family,Y.Blocks ∧ Y.Ready k δ c B ∧ Y.cycles≤
        (∑ s ∈ cycles (F.model.graph i),(F.model.law i).map (lengthOn s)) ∧
        2*(F.blockRank i:ℝ)*(F.model.law i).real Set.univ - (∫ x,lengthOn univ x ∂F.model.law i) ≤ Y.profit := by
    let G := F.model.graph i
    let μ := F.model.law i
    have conn : connectedOn G univ univ=true := (F.adm i).2.1
    have : IsFiniteMeasure μ := (F.adm i).1
    obtain ⟨w,_⟩ := ((cut_iff_vertex G univ).mp conn).1
    have near : (univ : Finset (Fin (F.model.vertices i))).Nonempty := ⟨w,mem_univ _⟩
    have inside : Inside G univ univ := fun _ _ => ⟨mem_univ _,mem_univ _⟩
    let P := decomposeSet G univ univ inside near
    obtain ⟨sep,_,raw⟩ := decomposition_bounds G univ univ inside near
    let Y := pieceFamily G μ P (F.adm i).2.2.1 (F.adm i).2.2.2
    obtain ⟨r,m,z⟩ := piece_bills G μ P (F.adm i).2.2.1 (F.adm i).2.2.2
    refine ⟨Y,?_,piece_ready G μ P (F.adm i).2.2.1 (F.adm i).2.2.2 ?_,z.le.trans (piece_cycle_bound G μ P sep),?_⟩
    · intro u
      let a := (Fintype.equivFin ↥P).symm u
      exact encoded_block G a.val.property.2.1 a.val.property.2.2
    · intro p _
      have lift : CycleLifts (encoded G p.property.2.1) G := fun f hf => encoded_lifts G p.property.2.1 f hf
      exact ⟨lift.count_le.trans (ready.1 i),lift.rateTest (ready.2 i)⟩
    · have costs : (∫ x,∑ p∈P,pieceCost G x p ∂μ) ≤ ∫ x,lengthOn univ x ∂μ :=
        integral_mono_ae (integrable_finsetSum P (fun p _ => piece_integrable G μ (F.adm i).2.2.1 (F.adm i).2.2.2 p))
          (F.adm i).2.2.2 ((F.adm i).2.2.1.mono (fun x hx => cost_bound G P sep univ
            (fun _ _ => subset_univ _) x (fun e => (hx e).le)))
      have lower : F.blockRank i ≤ ∑ p∈P,pieceRank G p := by simpa [Family.blockRank] using raw
      have rank := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr lower) (measureReal_nonneg (μ:=μ) (s:=Set.univ))
      rw [Nat.cast_sum] at rank
      change _ ≤ 2*Y.rank-Y.cost
      change Y.rank = _ at r
      change Y.cost = _ at m
      rw [r,m]
      linarith only [rank,costs]
  choose Y blocks works dominated profit using row
  let Z := PacketFamilies.gather Y
  have out : Z.Blocks := by
    let E := (Fintype.equivFin ((i : Fin F.size) × Fin (Y i).size)).symm
    intro j
    exact blocks (E j).1 (E j).2
  have pay := sum_le_sum (s:=univ) (fun i _ => profit i)
  simp only [sum_sub_distrib,mul_assoc,← mul_sum] at pay
  obtain ⟨_,_,cycles,pr⟩ := PacketFamilies.totals Y
  obtain ⟨dom,_,_,gain⟩ := Z.prune_spec
  refine ⟨Z.prune,Z.prune_blocks out,Z.prune_affordable,PacketFamilies.ready _ works,
    dom.trans (cycles.le.trans (sum_le_sum (fun i _ => dominated i))),?_⟩
  exact (show F.profit≤∑ i,(Y i).profit from pay).trans (pr.ge.trans gain)

/-- The paper form of the packet conclusion. The subsequence is fixed before
the matching thresholds and the vanishing profit error. Each actual output
row is a cyclic block and is supported on lengths of cost at most twice rank. -/
theorem strong_packet_limit {C : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C) (geom : FinitePacketSplit)
    {M R : ℝ} (S : ℕ→Decorated) (tight : Tight S)
    (bud : ∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ δ c B : ℝ,0<δ → 0<c → 0<B → ∀ ρ : ℝ,0<ρ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ j : ℕ in Filter.atTop,
        ∃ Y : Family,Y.Blocks ∧ Y.Affordable ∧ Y.Ready k δ c B ∧ Y.cycles≤(S (φ j)).carrier.cycles ∧
          (S (φ j)).carrier.profit-(6*(3*M+2*R+6)+ρ)/k ≤ Y.profit := by
  obtain ⟨φ,mφ,all⟩ := packet_limit_uniform cn cuts geom S tight bud
  refine ⟨φ,mφ,?_⟩
  intro δ c B dp cp bp ρ rp
  filter_upwards [all δ c B dp cp bp ρ rp] with k late
  filter_upwards [late] with j hj
  obtain ⟨Z,ready,cap,gain⟩ := hj
  obtain ⟨Y,blocks,aff,test,sub,pay⟩ := normalized_ready Z ready
  exact ⟨Y,blocks,aff,test,sub.trans cap,gain.trans pay⟩

end DistinctCycleLengths.Stations
