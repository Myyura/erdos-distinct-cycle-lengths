module
public import DistinctCycleLengths.StationPairEdges
public import DistinctCycleLengths.MeshBlockEmbed

/-! A pair of terminal paths at distinct stations forms a simple cycle,
including when their two sites on the tree coincide. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount TwoTrees RigidApex
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

private theorem path_fiber {i : Fin r.stationCount} {p : Finset (Fin (r.privateEdges i))}
    (P : PathSet (r.station i) (.inl false) (.inl true) p) {u : Finset r.Out}
    (ev : Circulation (collapsed r.tree r.site r.station) u) (sub : fiber u i ⊆ p) :
    fiber u i=∅ ∨ fiber u i=p := by
  obtain ⟨bounds,free⟩ := path_parity (r.station i) (by simp) P
  rcases boundary_dichotomy r.tree r.site r.station i ev with even|aff
  · exact Or.inl (free _ sub even)
  · right
    have even : Circulation (r.station i) (p \ fiber u i) := by
      intro x
      have eq : moment (r.station i) (p \ fiber u i) x + moment (r.station i) (fiber u i) x =
          moment (r.station i) p x := by
        simp only [moment,←sum_union sdiff_disjoint,sdiff_union_of_subset sub]
      rw [aff,bounds] at eq
      exact add_right_cancel (eq.trans (zero_add _).symm)
    exact Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp (free _ (sdiff_subset ..) even))

private theorem single_impossible {i : Fin r.stationCount} {u : Finset r.Out}
    (ev : Circulation (collapsed r.tree r.site r.station) u)
    (P : PathSet (r.station i) (.inl false) (.inl true) (fiber u i))
    (others : ∀ l, l≠i → fiber u l=∅) : False := by
  let X : OutV (Fin r.treeVertices) (fun l => Fin (r.privateVertices l)) → ZMod 2 :=
    fun z => match z with | .inl none => 1 | _ => 0
  have eq : moment (collapsed r.tree r.site r.station) ((fiber u i).map (putEdge i)) X =
      moment (collapsed r.tree r.site r.station) u X := by
    rw [fiber_map]
    simp only [moment,sum_filter]
    apply sum_congr rfl
    intro e he
    rcases e with a|⟨j,b⟩
    · simp [belongs,collapsed,onEnds,X]
    · by_cases same : j=i
      · simp [belongs,same]
      · have incl : b ∈ fiber u j := mem_fiber.mpr he
        rw [others j same] at incl
        exact False.elim (notMem_empty _ incl)
  have e := (path_parity (r.station i) (by simp) P).1 (X ∘ outPort (W:=fun l => Fin (r.privateVertices l)) r.site i)
  have one : moment (collapsed r.tree r.site r.station) ((fiber u i).map (putEdge i)) X=1 := by
    simpa [moment,collapsed,putEdge,onEnds,X,outPort] using e
  exact one_ne_zero (one.symm.trans (eq.trans (ev X)))

theorem TreeRow.pair_cycle {i j : Fin r.stationCount} (ne : i≠j)
    {p : Finset (Fin (r.privateEdges i))} {q : Finset (Fin (r.privateEdges j))}
    (P : PathSet (r.station i) (.inl false) (.inl true) p) (Q : PathSet (r.station j) (.inl false) (.inl true) q) :
    Cycle G ((r.pathPair p q).map r.edge.toEmbedding) := by
  apply BlockSplit.cycle_of_embedding (collapsed r.tree r.site r.station) G r.edge.toEmbedding r.vertex.toEmbedding r.incidence
  apply (abstract_circuit_iff ..).mp
  have left := r.pair_fiber_left ne p q
  have right := r.pair_fiber_right ne p q
  have both := r.pair_circulation ne P Q
  obtain ⟨a,ha⟩ := P.1.1
  refine ⟨⟨putEdge i a,mem_fiber.mp (show a ∈ fiber (r.pathPair p q) i by rwa [left])⟩,both,?_⟩
  intro u sub ev
  have mono (l) : fiber u l ⊆ fiber (r.pathPair p q) l := fun a ha => mem_fiber.mpr (sub (mem_fiber.mp ha))
  have outside (l) (hi : l≠i) (hj : l≠j) : fiber u l=∅ := by
    apply subset_empty.mp
    simpa only [r.pair_fiber_other hi hj p q] using mono l
  have casesI := path_fiber r P ev (by simpa only [left] using mono i)
  have casesJ := path_fiber r Q ev (by simpa only [right] using mono j)
  rcases casesI with h|h <;> rcases casesJ with g|g
  · left
    apply private_determination r.tree r.site r.station r.forest ev (fun x => by simp [moment])
    intro l
    have emp : fiber u l=∅ := by
      rcases eq_or_ne l i with rfl|hi
      · exact h
      rcases eq_or_ne l j with rfl|hj
      · exact g
      exact outside l hi hj
    simpa [fiber] using emp
  · exact (single_impossible r ev (by rw [g]; exact Q) (fun l hj => by
      rcases eq_or_ne l i with rfl|hi
      · exact h
      exact outside l hi hj)).elim
  · exact (single_impossible r ev (by rw [h]; exact P) (fun l hi => by
      rcases eq_or_ne l j with rfl|hj
      · exact g
      exact outside l hi hj)).elim
  · right
    apply private_determination r.tree r.site r.station r.forest ev both
    intro l
    rcases eq_or_ne l i with rfl|hi
    · exact h.trans left.symm
    rcases eq_or_ne l j with rfl|hj
    · exact g.trans right.symm
    exact (outside l hi hj).trans (r.pair_fiber_other hi hj p q).symm

end
end DistinctCycleLengths.Stations
