module
public import DistinctCycleLengths.StationMixedCycles
public import DistinctCycleLengths.StationOrdinary
public import DistinctCycleLengths.RateTest

/-! Bounds for a mixed cyclic block on the actual edges of one ordinary packet. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount TwoTrees RigidApex Filter
open scoped Classical Topology
variable {m n u v : ℕ} {G : Edges m n} (r : TreeRow G) (K : Edges u v)
variable (emb : Fin u ↪ OutE (Fin r.treeEdges) (fun i => Fin (r.privateEdges i)))
variable (sites : Finset (Fin r.stationCount))

def TreeRow.options (sites : Finset (Fin r.stationCount)) (i : Fin r.stationCount) :=
  if i∈sites then terminalPaths r.station i else ∅

private theorem uses_site (inside : ∀ e i,belongs i (emb e) → i∈sites) {i} {z : Finset (Fin u)}
    (active : (fiber (z.map emb) i).Nonempty) : i∈sites := by
  obtain ⟨b,hb⟩ := active
  obtain ⟨e,_,same⟩ := mem_map.mp (mem_fiber.mp hb)
  apply inside e i
  rw [same]
  rfl

structure MixedPacket : Prop where
  block : isCyclicBlock K=true
  actual : ∀ z∈cycles K,Circuit (collapsed r.tree r.site r.station) (z.map emb)
  inside : ∀ e i,belongs i (emb e) → i∈sites
  outside : ∀ i,∃ e,¬belongs i (emb e)

variable {r K emb sites} (P : MixedPacket r K emb sites)
variable {J : Type*} [Fintype J] (out : J → ↥(cycles K)) (inject : Function.Injective out)

include P in
private theorem seen_le (i : Fin r.stationCount) :
    (available r.station (fun j => (out j).val.map emb) i).card ≤ (r.options sites i).card := by
  apply card_le_card
  intro p hp
  obtain ⟨occ,path⟩ := mem_filter.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp occ
  have incl := uses_site r emb sites P.inside path.1.1
  simp only [TreeRow.options,incl,ite_true]
  exact mem_filter.mpr ⟨mem_univ _,path⟩

include P inject in
private theorem number_bound :
    let N := ∑ i,(available r.station (fun j => (out j).val.map emb) i).card
    (Fintype.card J:ℝ) ≤ (∑ i,((pathDifferences (r.options sites i)).card:ℝ))+1+N+(N.choose 2:ℕ) := by
  have count := family_count_with_internal r.tree r.site r.station r.forest (fun j => (out j).val.map emb)
    (fun a b eq => inject (Subtype.ext (map_injective emb eq))) (fun j => P.actual _ (out j).property)
    (fun i => pathDifferences (r.options sites i)) (fun j i whole cyc => by
      obtain ⟨e,oe⟩ := P.outside i
      have incl := uses_site r emb sites P.inside cyc.1.1
      simpa [TreeRow.options,incl] using mixed_internal r K emb P.actual P.block (out j).property whole cyc oe)
  push_cast
  exact_mod_cast (show _ from count.trans_eq (by omega))

variable {k : ℕ} {ε : ℝ}
private theorem internal_limit (ep : 0≤ε) (small : ∀ i∈sites,((terminalPaths r.station i).card:ℝ) ≤ ε*k)
    (budget : (∑ i∈sites,(terminalPaths r.station i).card) ≤ k) :
    (∑ i,((pathDifferences (r.options sites i)).card:ℝ)) ≤ ε*(k:ℝ)^2/2 := by
  have size : (∑ i,(r.options sites i).card) ≤ k := by simpa [TreeRow.options,apply_ite Finset.card,←sum_filter] using budget
  apply internal_budget (fun i => (r.options sites i).card) _ (fun _ => card_differences _) _ (by exact_mod_cast size) ep (Nat.cast_nonneg _)
  intro i
  by_cases hi : i∈sites
  · simpa [TreeRow.options,hi] using small i hi
  · simp [TreeRow.options,hi,mul_nonneg ep (Nat.cast_nonneg (α:=ℝ) k)]

include P in
theorem mixed_count (large : 8≤(k:ℝ)) (ep : 0≤ε) (em : ε≤1/4)
    (small : ∀ i∈sites,((terminalPaths r.station i).card:ℝ) ≤ ε*k)
    (budget : (∑ i∈sites,(terminalPaths r.station i).card) ≤ k) : (cycles K).card≤k^2 := by
  let idOut (j : ↥(cycles K)) := j
  have size : (∑ i,(r.options sites i).card) ≤ k := by simpa [TreeRow.options,apply_ite Finset.card,←sum_filter] using budget
  have bound := number_bound P idOut (fun _ _ eq => eq)
  rw [Fintype.card_coe] at bound
  exact total_packet_bound large em (internal_limit ep small budget)
    ((sum_le_sum (fun i _ => seen_le P idOut i)).trans size) bound

theorem mixed_threshold {B c : ℝ} (bp : 0<B) (cp : 0<c) :
    ∃ ε : ℝ,0<ε ∧ ε≤1/4 ∧ ∀ᶠ k : ℕ in atTop,
    ∀ {m n u v : ℕ} {G : Edges m n} (r : TreeRow G) (K : Edges u v)
      (emb : Fin u ↪ OutE (Fin r.treeEdges) (fun i => Fin (r.privateEdges i))) (sites : Finset (Fin r.stationCount)),
      MixedPacket r K emb sites →
      (∀ i∈sites,((terminalPaths r.station i).card:ℝ) ≤ ε*k) →
      (∑ i∈sites,(terminalPaths r.station i).card) ≤ k →
      (cycles K).card ≤ k^2 ∧ ∀ δ : ℝ, RateTest K δ (c*k^2) (B*Real.log k) := by
  obtain ⟨ε,ep,em,good⟩ := low_rank_thresholds bp cp
  refine ⟨ε,ep,em,?_⟩
  filter_upwards [good,eventually_ge_atTop 8] with k hk big m n u v G r K emb sites P small budget
  refine ⟨mixed_count P (by exact_mod_cast big) ep.le em small budget,?_⟩
  intro δ
  right
  intro j out inject rank
  let rows (a : Fin j) := (out a).val.map emb
  obtain ⟨d,ds,dc⟩ := inventory_rank r.tree r.site r.station rows (fun a => P.actual _ (out a).property)
  let p (i : Fin r.stationCount) := (available r.station rows i).card
  have paths (i) : (p i:ℝ) ≤ ε*k := by
    have le := (Nat.cast_le (α:=ℝ)).mpr (seen_le P out i)
    by_cases hi : i∈sites
    · exact le.trans (by simpa [TreeRow.options,hi] using small i hi)
    · exact le.trans (by simp [TreeRow.options,hi,mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) k)])
  have rk : binaryRank rows=binaryRank (fun a => (out a).val) := embedding_rank _ emb
  have mass := projected_path_mass p d hk.1 ep.le (by exact_mod_cast ds) (rk ▸ rank : (binaryRank rows:ℝ) ≤ B*Real.log k) paths dc
  have all := number_bound P out inject
  simp only [Fintype.card_fin] at all
  apply hk.2 (internal_limit ep.le small budget) (show (binaryRank rows:ℝ)≤_ by rwa [rk]) _ all
  simpa only [Nat.cast_sum,p] using mass

end DistinctCycleLengths.Stations
end
