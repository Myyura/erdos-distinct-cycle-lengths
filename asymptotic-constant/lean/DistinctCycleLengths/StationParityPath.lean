module
public import DistinctCycleLengths.RigidPathCount
public import DistinctCycleLengths.EvenCircuits

/-! A terminal boundary with no nonempty even subset is a simple path. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex
open scoped Classical symmDiff

private theorem boundary_path {m n : ℕ} (g : Edges m n) {z : Finset (Fin m)} {u v : Fin n}
    (ne : u≠v) (affine : ∀ x, moment g z x = x u+x v)
    (free : ∀ s ⊆ z, Circulation g s → s=∅) : OpenPath g u v z := by
  let H := addClosingEdge g u v
  let Z := closePath z
  have closed : Circulation H Z := by
    intro x
    have eq : moment H Z x = x u+x v+moment g z x := by simp [moment,H,Z,addClosingEdge,closePath]
    rw [eq,affine,ZModModule.add_self]
  have noMark (s : Finset (Fin (m+1))) (sub : s⊆Z) (off : 0∉s) (ev : Circulation H s) : s=∅ := by
    let t := removeClosingEdge s
    have code : t.map (Fin.succEmb m)=s := by
      ext a
      refine Fin.cases (by simp [off]) (fun i => ?_) a
      simp [t,removeClosingEdge]
    have take : t⊆z := by
      intro i hi
      have h := sub (mem_filter.mp hi).2
      simpa [Z,closePath] using h
    have even : Circulation g t := by
      intro x
      have h := ev x
      rw [← code] at h
      simpa [moment,H,addClosingEdge] using h
    rw [← code,free t take even,map_empty]
  apply openPath_of_closed_cycle g u v ne
  apply (abstract_circuit_iff H Z).mp
  refine ⟨⟨0,mem_insert_self ..⟩,closed,?_⟩
  intro s sub ev
  by_cases marked : 0∈s
  · right
    have parity : EvenEdges H (Z ∆ s) := fun i => by
      rw [boundary_symmetric_difference,circulation_iff.mp closed i,circulation_iff.mp ev i,zero_add]
    have diff : Z ∆ s = Z \ s := by
      ext e
      have inc : e∈s → e∈Z := fun h => sub h
      simp [mem_symmDiff]; tauto
    rw [diff] at parity
    have emp := noMark _ (sdiff_subset ..) (by simp [marked]) (circulation_iff.mpr parity)
    exact Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp emp)
  · exact Or.inl (noMark s sub marked ev)

theorem terminal_path_of_boundary {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (g : E → V × V) {z : Finset E} {u v : V} (ne : u≠v)
    (affine : ∀ x, moment g z x = x u+x v)
    (free : ∀ s ⊆ z, Circulation g s → s=∅) : PathSet g u v z := by
  let e := Fintype.equivFin E
  let f := Fintype.equivFin V
  let G := labelled e f g
  apply (path_relabel e f g u v z).mp
  apply boundary_path G (f.injective.ne ne)
  · intro x
    simpa [moment,G,labelled] using affine (x ∘ f)
  · intro s sub ev
    have eq : (s.map e.symm.toEmbedding).map e.toEmbedding = s := by ext a; simp
    have inc : s.map e.symm.toEmbedding ⊆ z := map_subset_map.mp (eq.symm ▸ sub)
    have even := (labelled_circulation e f g (s.map e.symm.toEmbedding)).mp (eq.symm ▸ ev)
    rw [← eq,free _ inc even,map_empty]

end DistinctCycleLengths.Stations
