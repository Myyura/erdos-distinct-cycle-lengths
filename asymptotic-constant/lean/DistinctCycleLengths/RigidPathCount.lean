module
public import DistinctCycleLengths.RigidReduction
public import DistinctCycleLengths.MeshOpenPath

/-! Transporting the labelled two-connected path estimate to ordinary
simple graphs, so that the apex-deleted graph supplies its full path count. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical

variable {V E : Type*} [DecidableEq V]
def PathSet (g : E → V × V) (u v : V) (s : Finset E) : Prop :=
  ColorConnected g s ∧ degree g s u = 1 ∧ degree g s v = 1 ∧
    ∀ w, w ≠ u → w ≠ v → degree g s w = 0 ∨ degree g s w = 2

theorem path_relabel {m n} (i : E ≃ Fin m) (j : V ≃ Fin n)
    (g : E → V × V) (u v : V) (s : Finset E) :
    OpenPath (labelled i j g) (j u) (j v) (s.map i.toEmbedding) ↔ PathSet g u v s := by
  rw [OpenPath,PathSet,labelled_connected, labelled_degree, labelled_degree]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h w hu hv
    simpa only [labelled_degree] using h (j w) (j.injective.ne hu) (j.injective.ne hv)
  · intro h w hu hv
    obtain ⟨w,rfl⟩ := j.surjective w
    simpa only [labelled_degree] using h w (fun h => hu (congrArg j h)) (fun h => hv (congrArg j h))

variable [Fintype V]
omit [DecidableEq V] in
private theorem cut_ends (Y : SimpleGraph V) {k} (h : VertexConnectivity Y k)
    (R : Finset V) (hr : R.card < k) :
    VertexConnected (ends Y) (· ∉ R) (fun _ => True) := by
  have hlt : R.card < (univ : Finset V).card := by simpa using hr.trans h.1
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨⟨w,hw⟩,?_⟩
  intro c align
  apply h.2 R hr c
  intro u hu z hz adj
  let e : Y.edgeSet := ⟨s(u,z),adj⟩
  have eq : s((ends Y e).1,(ends Y e).2) = s(u,z) := e.val.out_eq
  rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩
  · simpa [l,r] using align e trivial (l ▸ hu) (r ▸ hz)
  · simpa [l,r] using (align e trivial (l ▸ hz) (r ▸ hu)).symm

omit [DecidableEq V] in
theorem simple_cyclic_block (Y : SimpleGraph V) {m n} (i : Y.edgeSet ≃ Fin m) (j : V ≃ Fin n)
    (h : VertexConnectivity Y 2) : isCyclicBlock (labelled i j (ends Y)) = true := by
  have hn : 2<n := (Fintype.card_fin n ▸ Fintype.card_congr j) ▸ h.1
  simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine Or.inr ⟨?_,Or.inr ⟨⟨hn,?_⟩,?_⟩⟩
  · intro a ne
    obtain ⟨e,rfl⟩ := i.surjective a
    rw [labelled_apply] at ne
    have same := j.injective ne
    have diag : e.val.IsDiag := by
      have eq : s((ends Y e).1,(ends Y e).2) = e.val := e.val.out_eq
      rw [←eq,Sym2.mk_isDiag_iff]; exact same
    exact Y.not_isDiag_of_mem_edgeSet e.property diag
  · rw [cut_relabel]
    simpa using cut_ends Y h ∅ (by simp)
  · intro v
    obtain ⟨v,rfl⟩ := j.surjective v
    rw [cut_relabel]
    simpa using cut_ends Y h {v} (by simp)

theorem simple_paths_lower (Y : SimpleGraph V) [DecidableRel Y.Adj] (h : VertexConnectivity Y 2)
    {u v : V} (hne : u ≠ v) :
    (Y.edgeFinset.card+1-Fintype.card V)+1 ≤
      (univ.filter (PathSet (ends Y) u v)).card := by
  classical
  let i := Fintype.equivFin Y.edgeSet
  let j := Fintype.equivFin V
  let A := univ.filter (PathSet (ends Y) u v)
  let H := labelled i j (ends Y)
  let B := pathSets H (j u) (j v)
  let mapping : ↥A ≃ ↥B := i.finsetCongr.subtypeEquiv (fun s => by
    change s ∈ A ↔ s.map i.toEmbedding ∈ B
    simp only [A,B,pathSets,mem_filter,mem_univ,true_and,H,path_relabel])
  have hc := Fintype.card_congr mapping
  simp only [Fintype.card_coe] at hc
  change _ ≤ A.card
  rw [hc,Y.edgeFinset_card]
  exact cyclic_block_path_count H (j u) (j v) (simple_cyclic_block Y i j h) (j.injective.ne hne)

end DistinctCycleLengths.RigidApex
