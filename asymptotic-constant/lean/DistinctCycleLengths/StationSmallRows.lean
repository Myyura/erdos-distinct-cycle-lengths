module
public import DistinctCycleLengths.StationRowAssembly
public import DistinctCycleLengths.StationPiecePartition

/-! Small station components and background rows in the finite packing.
Their source blocks are decomposed with no Euler loss. Entire rows over
the cycle cutoff enter the exceptional family after the Borel restriction. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset MeasureTheory MetricFamily Mesh Mesh.Subdivision Mesh.Cutoff Mesh.BlockSplit Mesh.EarCount Exhaustion TwoTrees
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private theorem empty_station_rank {m n : ℕ} {G : Edges m n} (r : TreeRow G) (zero : r.stationCount=0) :
    m+1-n=0 := by
  have e := Fintype.card_congr r.edge
  have v := Fintype.card_congr r.vertex
  have z : IsEmpty (Fin r.stationCount) := ⟨fun i => by have := i.isLt; omega⟩
  let := z
  simp only [OutE,OutV,Private,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Fintype.card_option,
    Finset.sum_of_isEmpty,add_zero] at e v
  have t := r.treeSize
  omega

private theorem small_row_cost {m n : ℕ} {G : Edges m n} (r : Row G) (μ : Measure (Fin m→ℝ))
    {V q H : ℕ} (small : r.atom.v≤V) {u : ℝ} (rich : q<(cycles G).card)
    (rank : u≤2*((m+1-n:ℕ):ℝ)*μ.real Set.univ)
    (cost : u≤∫ x in {x : Fin m→ℝ | lengthOn univ x≤2*((m+1-n:ℕ):ℝ)},lengthOn univ x ∂μ) :
    u ≤ r.backgroundCost q μ+2*((r.atom.strip V q:ℝ)*μ.real Set.univ)+4*((r.rankTail H:ℝ)*μ.real Set.univ) := by
  cases r with
  | background _ =>
    simpa [Row.backgroundCost,Row.atom,AtomRow.strip,Row.rankTail,rich] using cost
  | stations r =>
    change r.stationCount≤V at small
    have tail : 0≤((Row.stations r).rankTail H:ℝ)*μ.real Set.univ := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    change u≤0+2*((((if r.stationCount≤V ∧ q<(cycles G).card then
      if 0<r.stationCount then m+1-n else 0 else 0):ℕ):ℝ)*μ.real Set.univ)+4*_
    simp only [small,rich,and_self,ite_true,zero_add]
    by_cases pos : 0<r.stationCount
    · simp only [pos,ite_true]
      linarith only [rank,tail]
    · have z := empty_station_rank r (by omega)
      simp only [pos,ite_false,Nat.cast_zero,zero_mul]
      rw [z,Nat.cast_zero,mul_zero,zero_mul] at rank
      linarith only [rank,tail]

theorem small_row_split (d : Decorated) (i : Fin d.carrier.size) (k V H : ℕ) (ε δ c B : ℝ)
    (_dp : 0<δ) (d1 : δ≤1) (small : (d.data.row i).atom.v≤V) : RowSplitAt d V H k ε δ c B i := by
  let F := d.carrier
  let G := F.model.graph i
  let μ := F.model.law i
  let r := d.data.row i
  let b := F.blockRank i
  have : IsFiniteMeasure μ := (F.adm i).1
  have conn : connectedOn G univ univ=true := (F.adm i).2.1
  obtain ⟨w,hw⟩ := ((cut_iff_vertex G univ).mp conn).1
  have near : (univ : Finset (Fin (F.model.vertices i))).Nonempty := ⟨w,mem_univ _⟩
  have inside : Inside G univ univ := fun _ _ => ⟨mem_univ _,mem_univ _⟩
  let P := decomposeSet G univ univ inside near
  obtain ⟨sep,_,raw⟩ := decomposition_bounds G univ univ inside near
  have rankEq : (∑ p∈P,pieceRank G p)=b := by
    apply le_antisymm (rank_resources G conn sep)
    simpa [b,Family.blockRank,F] using raw
  have mass := measureReal_nonneg (μ:=μ) (s:=Set.univ)
  have tpos : 0 ≤ ((r.rankTail H:ℝ)*μ.real Set.univ) := mul_nonneg (Nat.cast_nonneg _) mass
  let t := ⌊δ*(k:ℝ)^2⌋₊
  have bgpos : 0≤r.backgroundCost t μ := by
    cases r with
    | stations s => rfl
    | background _ =>
      by_cases qh : t < (cycles (d.carrier.model.graph i)).card
      · simp only [Row.backgroundCost,qh,ite_true]
        apply integral_nonneg_of_ae
        apply ae_mono Measure.restrict_le_self
        exact (F.adm i).2.2.1.mono (fun x hx => sum_nonneg (fun e _ => (hx e).le))
      · simp [Row.backgroundCost,qh]
  have cheap : r.atom.clipped V k=0 ∧ r.atom.high V ⌊ε*k⌋₊=0 := by
    have nv : ¬V<r.atom.v := Nat.not_lt.mpr small
    simp [AtomRow.clipped,AtomRow.high,nv]
  have source : (2*(b:ℝ)*μ.real Set.univ-(∫ x,lengthOn univ x ∂μ)
      -(6/k)*((r.atom.clipped V k:ℝ)*μ.real Set.univ)-2*((r.atom.high V ⌊ε*k⌋₊:ℝ)*μ.real Set.univ)) =
      2*(b:ℝ)*μ.real Set.univ-(∫ x,lengthOn univ x ∂μ)-0*μ.real Set.univ := by simp [cheap]
  change ∃ O U : Family, O.Ready k δ c B ∧ O.cycles+U.cycles≤(∑ C ∈ cycles G,μ.map (lengthOn C)) ∧
    _ ∧ U.cost≤r.backgroundCost t μ+2*((r.atom.strip V t:ℝ)*μ.real Set.univ)+4*((r.rankTail H:ℝ)*μ.real Set.univ)
  by_cases rich : t < (cycles G).card
  · obtain ⟨O,U,ready,caps,gain,rank,cost⟩ := families_of_piece_partition G μ (F.adm i).2.2.1 (F.adm i).2.2.2 ∅ P
      (by simp) (by simpa using sep) (k:=k) (δ:=δ) (c:=c) (B:=B) (loss:=0) (by simp) le_rfl (by
        simp only [empty_union,sub_zero,← Nat.cast_sum,rankEq]; rfl)
    refine ⟨O,U,ready,caps,source.le.trans gain,small_row_cost r μ small rich ?_ cost⟩
    change U.cost≤2*(b:ℝ)*μ.real Set.univ
    simpa only [← Nat.cast_sum,rankEq] using rank
  · have few : ((cycles G).card:ℝ) ≤ δ*(k:ℝ)^2 := by
      have flo := Nat.floor_le (mul_nonneg _dp.le (sq_nonneg (k:ℝ)))
      exact (Nat.cast_le.mpr (le_of_not_gt rich)).trans flo
    have ready (p) (_ : p∈P) : PieceReady G k δ c B p := by
      have lifts : CycleLifts (encoded G p.property.2.1) G := fun f hf => encoded_lifts G p.property.2.1 f hf
      have sz := (Nat.cast_le (α:=ℝ)).mpr lifts.count_le
      have size := sz.trans few
      exact ⟨by exact_mod_cast size.trans (show δ*(k:ℝ)^2≤(k:ℝ)^2 by nlinarith only [mul_le_mul_of_nonneg_right d1 (sq_nonneg (k:ℝ))]),Or.inl size⟩
    obtain ⟨O,U,go,caps,gain,rank,_⟩ := families_of_piece_partition G μ (F.adm i).2.2.1 (F.adm i).2.2.2 P ∅
      (by simp) (by simpa using sep) ready (loss:=0) le_rfl (by
        simp only [union_empty,sub_zero,← Nat.cast_sum,rankEq]; rfl)
    refine ⟨O,U,go,caps,source.le.trans gain,?_⟩
    simp only [sum_empty,mul_zero,zero_mul] at rank
    have sp : 0≤((r.atom.strip V t:ℝ)*μ.real Set.univ) := mul_nonneg (Nat.cast_nonneg _) mass
    linarith only [rank,bgpos,tpos,sp]

end DistinctCycleLengths.Stations
