module
public import DistinctCycleLengths.StationBoundary
public import DistinctCycleLengths.StationParityPath
public import DistinctCycleLengths.NetworkLiftCount

/-! A nonempty component-cycle projection is a single internal cycle,
or it is a simple terminal path. Private edges determine the whole
component cycle. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset TwoTrees Mesh.EarCount Mesh.Subdivision RigidApex
open scoped Classical
variable {A V I : Type*} {B W : I → Type*}
variable [Fintype A] [Fintype V] [Fintype I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable [DecidableEq V] [DecidableEq I] [∀ i,DecidableEq (W i)]
variable (tree : A → V × V) (site : I → V) (station : (i : I) → B i → External (W i) × External (W i))

omit [Fintype A] [Fintype V] [Fintype I] [DecidableEq V] in
theorem classify_projection {s : Finset (OutE A B)} (actual : Circuit (collapsed tree site station) s)
    (j : I) (active : (fiber s j).Nonempty) :
    (s = (fiber s j).map (putEdge (A:=A) j) ∧ Cycle (station j) (fiber s j)) ∨
      PathSet (station j) (.inl false) (.inl true) (fiber s j) := by
  classical
  have inside : (fiber s j).map (putEdge (A:=A) j) ⊆ s := by rw [fiber_map]; exact filter_subset ..
  have claim (t : Finset (B j)) (sub : t ⊆ fiber s j) (even : Circulation (station j) t) :
      t=∅ ∨ (t=fiber s j ∧ t.map (putEdge (A:=A) j)=s) := by
    have inc : t.map (putEdge (A:=A) j) ⊆ (fiber s j).map (putEdge (A:=A) j) := map_subset_map.mpr sub
    have res := actual.2.2 _ (inc.trans inside) (put_circulation tree site station j even)
    rcases res with emp|all
    · exact Or.inl (map_eq_empty.mp emp)
    · exact Or.inr ⟨map_injective (putEdge (A:=A) j) (Subset.antisymm inc (all ▸ inside)),all⟩
  rcases boundary_dichotomy tree site station j actual.2.1 with ev|aff
  · left
    obtain ⟨_,whole⟩ := (claim _ Subset.rfl ev).resolve_left active.ne_empty
    refine ⟨whole.symm,(abstract_circuit_iff ..).mp ⟨active,ev,?_⟩⟩
    intro t sub even
    exact (claim t sub even).imp_right And.left
  · right
    apply terminal_path_of_boundary (station j) (by simp) aff
    intro t sub even
    rcases claim t sub even with emp|⟨rfl,_⟩
    · exact emp
    · let x : External (W j) → ZMod 2 := fun z => match z with
        | .inl true => 1
        | _ => 0
      have one : x (.inl false)+x (.inl true)=1 := by simp [x]
      exact (zero_ne_one (((even x).symm.trans (aff x)).trans one)).elim

omit [Fintype A] [Fintype V] [Fintype I] [∀ i,Fintype (W i)] [DecidableEq V] [DecidableEq I]
    [∀ i,DecidableEq (W i)] in
theorem private_determination (forest : Forest tree) {s t : Finset (OutE A B)}
    (first : Circulation (collapsed tree site station) s) (second : Circulation (collapsed tree site station) t)
    (projections : ∀ j, fiber s j=fiber t j) : s=t := by
  apply station_determines tree site station forest first second
  ext z
  rcases z with ⟨i,b⟩
  have eq := Finset.ext_iff.mp (projections i) b
  simpa only [mem_fiber,mem_toRight,putEdge,Function.Embedding.coeFn_mk] using eq

end DistinctCycleLengths.Stations
