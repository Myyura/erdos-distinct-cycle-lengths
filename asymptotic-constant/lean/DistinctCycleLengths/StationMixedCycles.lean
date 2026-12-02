module
public import DistinctCycleLengths.StationBlockEdges
public import DistinctCycleLengths.StationFamilies
public import DistinctCycleLengths.StationInternalCycles
public import DistinctCycleLengths.StationPathParity
public import DistinctCycleLengths.StationCode

/-! In a packet block with an external cycle edge, each cycle wholly
inside the marked station is the symmetric difference of two terminal
paths of that station. This also applies to stations with side branches. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.EarCount Mesh.Subdivision RigidApex TwoTrees MetricTrees
open scoped Classical symmDiff

def pathDifferences {E : Type*} [DecidableEq E] (p : Finset (Finset E)) : Finset (Finset E) :=
  (p.powersetCard 2).image (fun s => s.fold (· ∆ ·) ∅ id)

theorem card_differences {E : Type*} [DecidableEq E] (p : Finset (Finset E)) :
    (pathDifferences p).card ≤ p.card.choose 2 := by
  exact card_image_le.trans (card_powersetCard ..).le

theorem mem_differences {E : Type*} [DecidableEq E] {p : Finset (Finset E)} {a b : Finset E}
    (ha : a∈p) (hb : b∈p) (ab : a≠b) : a ∆ b ∈ pathDifferences p := by
  apply mem_image.mpr
  refine ⟨{a,b},mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair ab⟩,?_⟩
  simp [ab]

variable {m n u v : ℕ} {G : Edges m n} (r : TreeRow G) (K : Edges u v)
variable (emb : Fin u ↪ OutE (Fin r.treeEdges) (fun i => Fin (r.privateEdges i)))
variable (valid : ∀ s∈cycles K,Circuit (collapsed r.tree r.site r.station) (s.map emb))

private theorem fiber_xor {A I : Type*} {B : I→Type*} [∀ i,Fintype (B i)] [DecidableEq I]
    [∀ i,DecidableEq (B i)] [DecidableEq A] {D : Type*} [DecidableEq D] (e : D ↪ OutE A B)
    (p q : Finset D) (i : I) :
    fiber (p.map e) i ∆ fiber (q.map e) i = fiber ((p ∆ q).map e) i := by
  classical
  ext b
  simp only [mem_symmDiff,mem_fiber]
  by_cases h : putEdge i b ∈ Set.range e
  · obtain ⟨a,ha⟩ := h
    rw [← ha]
    simp [mem_symmDiff]
  · have absent (z : Finset D) : putEdge i b ∉ z.map e := fun hz =>
      let ⟨a,_,eq⟩ := mem_map.mp hz; h ⟨a,eq⟩
    simp [absent]

include valid in
theorem mixed_internal {i : Fin r.stationCount} (block : isCyclicBlock K=true) {c : Finset (Fin u)}
    (hc : c ∈ cycles K) (whole : c.map emb = (fiber (c.map emb) i).map (putEdge i))
    (cyc : Cycle (r.station i) (fiber (c.map emb) i))
    {e : Fin u} (off : ¬belongs i (emb e)) :
    fiber (c.map emb) i ∈ pathDifferences (terminalPaths r.station i) := by
  have avoid {s : Finset (Fin u)} (pure : s.map emb=(fiber (s.map emb) i).map (putEdge i)) : e∉s := by
    intro mem
    have hit : emb e ∈ (s.map emb).filter (belongs i) := by rw [←fiber_map,←pure]; exact mem_map_of_mem _ mem
    exact off (mem_filter.mp hit).2
  obtain ⟨s,hs,t,ht,es,et,eq⟩ := cycle_as_marked_pair K block hc (avoid whole)
    (block_erase_spans K block e)
  have choices (a : Finset (Fin u)) (ha : a∈cycles K) (ea : e∈a) :
      fiber (a.map emb) i=∅ ∨ PathSet (r.station i) (.inl false) (.inl true) (fiber (a.map emb) i) := by
    by_cases emp : fiber (a.map emb) i=∅
    · exact Or.inl emp
    rcases classify_projection r.tree r.site r.station (valid a ha) i (nonempty_iff_ne_empty.mpr emp) with
        ⟨all,_⟩|p
    · exact (avoid all ea).elim
    · exact Or.inr p
  have diff := (fiber_xor emb s t i).trans (congrArg (fun z => fiber (z.map emb) i) eq)
  have no : ¬PathSet (r.station i) (.inl false) (.inl true) (fiber (c.map emb) i) := by
    intro path
    apply cyc.1.1.ne_empty
    exact (path_parity _ (by simp) path).2 _ Subset.rfl ((abstract_circuit_iff ..).mpr cyc).2.1
  rcases choices s hs es with se|sp <;> rcases choices t ht et with te|tp
  · simp [se,te] at diff
    exact (cyc.1.1.ne_empty diff.symm).elim
  · simp [se] at diff
    have idt : fiber (t.map emb) i=fiber (c.map emb) i := by simpa [symmDiff_def] using diff
    exact (no (idt ▸ tp)).elim
  · simp [te] at diff
    have ids : fiber (s.map emb) i=fiber (c.map emb) i := by simpa [symmDiff_def] using diff
    exact (no (ids ▸ sp)).elim
  · have distinct : fiber (s.map emb) i ≠ fiber (t.map emb) i := by
      intro same
      rw [same,symmDiff_self] at diff
      exact cyc.1.1.ne_empty diff.symm
    rw [←diff]
    exact mem_differences (mem_filter.mpr ⟨mem_univ _,sp⟩) (mem_filter.mpr ⟨mem_univ _,tp⟩) distinct

end DistinctCycleLengths.Stations
end
