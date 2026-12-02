module
public import DistinctCycleLengths.StationPieceTest
public import DistinctCycleLengths.StationLargeRow
public import DistinctCycleLengths.StationGroupCharge

/-! All but a rank-tight collection of original packet blocks pass the mesh tests. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount Mesh.Cutoff Mesh.BlockSplit RigidApex TwoTrees Filter
open scoped Classical Topology
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

theorem TreeRow.singleton_edges (i : Fin r.stationCount) : r.packetEdges {i}=r.stationEdges i := by
  ext e
  obtain ⟨v,rfl⟩ := r.edge.surjective e
  rw [r.stationEdges_iff]
  cases v with
  | inl a => simp [TreeRow.packetEdges,TreeRow.keptTree,r.singleton_hull,belongs]
  | inr z => obtain ⟨l,b⟩ := z; simp [TreeRow.packetEdges,belongs]

private theorem not_ready_many {k H : ℕ} {δ c B : ℝ} (dsmall : δ≤1) (bound : 2^H≤⌊δ*(k:ℝ)^2⌋₊)
    (dp : 0<δ) (p : Mesh.Cutoff.Piece G) (failed : ¬PieceReady G k δ c B p) :
    2^H < (pieceCycles G p).card := by
  rw [piece_cycle_count]
  by_contra! cap
  apply failed
  let K := encoded G p.property.2.1
  have ch : ((cycles K).card:ℝ) ≤ δ*(k:ℝ)^2 :=
    ((Nat.cast_le (α:=ℝ)).mpr (cap.trans bound)).trans (Nat.floor_le (by positivity))
  have total : ((cycles K).card:ℝ) ≤ (k:ℝ)^2 := ch.trans (by simpa using mul_le_mul_of_nonneg_right dsmall (sq_nonneg (k:ℝ)))
  exact ⟨by exact_mod_cast total, Or.inl ch⟩

private theorem partition_at {V H k : ℕ} {ε δ c B : ℝ} (kp : 0<k)
    (vsmall : V<r.stationCount) (many : 2≤r.stationCount) (ep : 0≤ε) (em : ε≤1/4)
    (dp : 0<δ) (ds : δ≤1) (cap : 2^H≤⌊δ*(k:ℝ)^2⌋₊)
    (test : ∀ (p : Mesh.Cutoff.Piece G) (s : Finset (Fin r.stationCount)),
      MixedPacket r (encoded G p.property.2.1) (r.pieceLabel p) s →
      (∀ i∈s, ((terminalPaths r.station i).card:ℝ) ≤ ε*k) →
      (∑ i∈s,(terminalPaths r.station i).card) ≤ k → PieceReady G k δ c B p) :
    LargePiecesAt r V H k ε δ c B := by
  classical
  obtain ⟨plan⟩ := r.light_plan (k:=k) ep (by linarith)
  let ready := PieceReady G k δ c B
  let good := plan.pieces.filter ready
  let bad := plan.pieces.filter (fun p => ¬ready p)
  have cover : good∪bad=plan.pieces := by ext p; simp [good,bad]; tauto
  have sep : Separate G (good∪bad) := cover ▸ plan.edge_separate
  have sepBad : Separate G bad := fun p hp q hq diff =>
    plan.edge_separate p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 diff
  let tail := univ.filter (fun i => H<r.stationRank i)
  have source (p) (hp : p∈bad) : ∃ i∈tail,edges G p ⊆ r.stationEdges i := by
    obtain ⟨part,fails⟩ := mem_filter.mp hp
    obtain ⟨s,hs,_,inc⟩ := plan.owner part
    have pure : ∃ i,edges G p ⊆ r.stationEdges i := by
      rcases (plan.member s hs).2 with light|⟨i,_,rfl⟩
      · by_contra! mixed
        apply fails (test p s (r.mixed_piece inc mixed) _ light.2)
        intro i hi
        have lt := (mem_filter.mp (light.1 hi)).2
        exact ((Nat.cast_le (α:=ℝ)).mpr lt).trans (Nat.floor_le (mul_nonneg ep (Nat.cast_nonneg _)))
      · exact ⟨i,(r.singleton_edges i) ▸ inc⟩
    obtain ⟨i,fit⟩ := pure
    have large := r.large_private fit (not_ready_many ds cap dp p fails)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,large⟩,fit⟩
  have rank := r.station_charge sepBad tail source
  refine ⟨good,bad,?_,sep,(fun p hp => (mem_filter.mp hp).2),?_,?_⟩
  · exact disjoint_left.mpr (fun _ hg hb => (mem_filter.mp hb).2 (mem_filter.mp hg).2)
  · simpa only [tail,sum_filter,Row.rankTail] using rank
  · rw [cover]
    exact r.real_rank_charge vsmall many kp plan

theorem large_packet_pieces {δ c B : ℝ} (dp : 0<δ) (ds : δ≤1) (cp : 0<c) (bp : 0<B) :
    ∃ ε : ℝ,0<ε ∧ ∀ᶠ k : ℕ in atTop,∀ V H : ℕ,k≤V → 2^H≤⌊δ*(k:ℝ)^2⌋₊ →
      ∀ {m n : ℕ} {G : Edges m n} (r : TreeRow G), V<r.stationCount → LargePiecesAt r V H k ε δ c B := by
  obtain ⟨ε,ep,em,ok⟩ := mixed_threshold bp cp
  refine ⟨ε,ep,?_⟩
  filter_upwards [ok,eventually_ge_atTop 2] with k hit big V H small cap m n G r many
  apply partition_at r (by omega) many (by omega) ep.le em dp ds cap
  intro p s mixed light budget
  obtain ⟨ct,test⟩ := hit r (encoded G p.property.2.1) (r.pieceLabel p) s mixed light budget
  exact ⟨ct,test _⟩

end DistinctCycleLengths.Stations
end
