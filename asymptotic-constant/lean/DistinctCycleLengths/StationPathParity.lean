module
public import DistinctCycleLengths.StationParityPath
public import DistinctCycleLengths.NetworkCycleLift

/-! A simple terminal path has precisely the prescribed binary boundary.
Every even subset is empty. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.EarCount Mesh.Subdivision RigidApex
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

private theorem closed_path {m n} (g : Edges m n) (u v : Fin n) (ne : u≠v)
    (s : Finset (Fin m)) (hp : OpenPath g u v s) :
    Cycle (addClosingEdge g u v) (closePath s) := by
  let H := addClosingEdge g u v
  refine ⟨⟨⟨0,mem_insert_self ..⟩,?_⟩,?_⟩
  · intro c align
    have rule (f) (hf : f∈s) : c (g f).1=c (g f).2 := align f.succ (by simpa [closePath] using hf)
    have cst := (path_port_color g s hp c rule).1
    have all (f) (hf : f∈closePath s) : c (H f).1=c u := by
      revert hf
      refine Fin.cases (fun _ => rfl) (fun i h => ?_) f
      exact cst i (by simpa [closePath] using h)
    exact fun a ha b hb => (all a ha).trans (all b hb).symm
  · intro w
    rw [closed_degree]
    rcases eq_or_ne w u with rfl|hu
    · simp [Ne.symm ne,hp.2.1]
    rcases eq_or_ne w v with rfl|hv
    · simp [ne,hp.2.2.1]
    simpa [Ne.symm hu,Ne.symm hv] using hp.2.2.2 w hu hv

theorem path_parity (g : E → V × V) {u v : V} (ne : u≠v) {s : Finset E} (p : PathSet g u v s) :
    (∀ x, moment g s x=x u+x v) ∧ (∀ t⊆s,Circulation g t → t=∅) := by
  classical
  let e := Fintype.equivFin E
  let f := Fintype.equivFin V
  let H := labelled e f g
  let S := s.map e.toEmbedding
  let K := addClosingEdge H (f u) (f v)
  have closed := (abstract_circuit_iff ..).mpr (closed_path H (f u) (f v) (f.injective.ne ne)
    S ((path_relabel ..).mpr p))
  constructor
  · intro x
    let c := x ∘ f.symm
    have eq := closed.2.1 c
    have sum : moment K (closePath S) c = x u+x v+moment g s x := by
      simp [K,S,c,H,moment,addClosingEdge,closePath,labelled]
    change moment K (closePath S) c=0 at eq
    rw [sum] at eq
    exact add_left_cancel (eq.trans (ZModModule.add_self (x u+x v)).symm)
  · intro t sub even
    let t' := (t.map e.toEmbedding).map (Fin.succEmb _)
    have inc : t'⊆closePath S := (map_subset_map.mpr (map_subset_map.mpr sub)).trans (subset_insert ..)
    have ev : Circulation K t' := by
      intro c
      simpa [t',moment,K,H,labelled,addClosingEdge] using even (c ∘ f)
    have miss : (0:Fin (Fintype.card E+1))∉t' := by simp [t']
    have no : t'≠closePath S := fun eq => miss (eq.symm ▸ mem_insert_self ..)
    have empty := (closed.2.2 _ inc ev).resolve_right no
    exact map_eq_empty.mp (map_eq_empty.mp empty)

end DistinctCycleLengths.Stations
