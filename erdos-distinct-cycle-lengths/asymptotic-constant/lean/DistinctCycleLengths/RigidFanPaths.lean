module
public import DistinctCycleLengths.RigidMenger
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! A three-fan from a specified outside vertex to a prescribed set. The
disjoint paths are truncated at their first contact with that set. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset HadwigerLean
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem tail_after_root {x y : V} (w : G.Walk x y) (p : w.IsPath) (ne : y≠x) :
    ∃ a : Off x,G.Adj x a.val ∧ ∃ q : (G.induce (Off x)).Path a ⟨y,ne⟩,∀ z∈q.val.support,z.val∈w.support := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons step w =>
    obtain ⟨valid,omitRoot⟩ := (Walk.cons_isPath_iff ..).mp p
    have ok (z) (hz : z∈w.support) : z∈Off x := fun eq => omitRoot (eq ▸ hz)
    let q := w.induce (Off x) ok
    have path : q.IsPath := by
      apply Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce (G := G) (Off x)).toHom)
      simpa [q] using valid
    refine ⟨⟨_,step.ne.symm⟩,step,⟨q,path⟩,?_⟩
    intro z hz
    change z∈(w.induce (Off x) ok).support at hz
    rw [Walk.support_induce] at hz
    exact List.mem_cons_of_mem _ (by simpa using hz)

structure Fan (G : SimpleGraph V) (x : V) (B : Finset V) where
  tip : Fin 3 → V
  inTarget : ∀ i,tip i∈B
  arm : ∀ i,G.Walk x (tip i)
  path : ∀ i,(arm i).IsPath
  first_hit : ∀ i z,z∈(arm i).support → z∈B → z=tip i
  meet : ∀ i j,i≠j → ∀ z,z∈(arm i).support → z∈(arm j).support → z=x

theorem fan_linkage (rigid : VertexConnectivity G 3) (x : V) (B : Finset V) (outside : x∉B) (big : 3≤B.card) :
    ∃ (P : IndexedPairs (Fin 3) (Off x)) (_L : IndexedLinkage (G.induce (Off x)) P),
      (∀ i,G.Adj x (P.start i).val) ∧ (∀ i,(P.finish i).val∈B) := by
  classical
  let H := G.induce (Off x)
  let A' := univ.filter (fun a : Off x => G.Adj x a.val)
  let B' := univ.filter (fun b : Off x => b.val∈B)
  have low (Q : Finset (Off x)) (sep : SetMenger.IsABSeparator H A' B' Q) : 3≤Q.card := by
    by_contra! small
    let f := Function.Embedding.subtype (fun y : V => y∈Off x)
    let R := Q.map f
    have few : R.card<3 := by simpa [R] using small
    have root : x∉R := by
      rintro h;obtain ⟨t,_,hit⟩ := mem_map.mp h;exact t.property hit
    obtain ⟨z,hz,rz⟩ := exists_mem_notMem_of_card_lt_card (few.trans_le big)
    obtain ⟨u,hu,v,hv,w,wp,avoid,_⟩ := ear_avoiding G rigid R few {x} {z}
      ⟨x,rfl,root⟩ ⟨z,rfl,rz⟩
    have ux : u=x := hu;have vz : v=z := hv
    subst u;subst v
    have ne : z≠x := fun h => outside (h ▸ hz)
    obtain ⟨a,xa,q,cover⟩ := tail_after_root w wp ne
    obtain ⟨t,tq,hit⟩ := sep a (mem_filter.mpr ⟨mem_univ _,xa⟩) ⟨z,ne⟩ (mem_filter.mpr ⟨mem_univ _,hz⟩) q
    exact avoid _ (cover t hit) (mem_map.mpr ⟨t,tq,rfl⟩)
  obtain ⟨P,L,hA,hB⟩ := SetMenger.exists_linkage_of_separator_lower_bound H A' B' 3 low
  exact ⟨P,L,fun i => (mem_filter.mp (hA i)).2,fun i => (mem_filter.mp (hB i)).2⟩


theorem exists_fan (rigid : VertexConnectivity G 3) (x : V) (B : Finset V) (outside : x∉B) (big : 3≤B.card) :
    Nonempty (Fan G x B) := by
  classical
  obtain ⟨P,L,adj,hit⟩ := fan_linkage rigid x B outside big
  let inc := SimpleGraph.Embedding.induce (G := G) (Off x)
  let tail (i : Fin 3) := (L.path i).val.map inc.toHom
  let w (i : Fin 3) : G.Walk x (P.finish i).val := Walk.cons (adj i) (tail i)
  have on_tail (i : Fin 3) {z : V} (hz : z∈(tail i).support) : ∃ t : Off x,t∈(L.path i).val.support ∧ t.val=z := by
    change z∈((L.path i).val.map inc.toHom).support at hz
    rw [Walk.support_map] at hz
    exact List.mem_map.mp hz
  have valid (i) : (w i).IsPath := by
    have path : (tail i).IsPath := (L.path i).property.map (f := inc.toHom) inc.injective
    apply (Walk.cons_isPath_iff ..).mpr;refine ⟨path,?_⟩
    intro h;obtain ⟨t,_,eq⟩ := on_tail i h;exact t.property eq
  have both (i j) (ne : i≠j) (z) (hi : z∈(w i).support) (hj : z∈(w j).support) : z=x := by
    by_contra neq
    obtain ⟨t,ht,zt⟩ := on_tail i ((List.mem_cons.mp hi).resolve_left neq)
    obtain ⟨u,hu,zu⟩ := on_tail j ((List.mem_cons.mp hj).resolve_left neq)
    have eq : t=u := Subtype.ext (zt.trans zu.symm)
    exact Set.disjoint_left.mp (L.disjoint ne) ht (eq ▸ hu)
  have shortest (i) := (w i).exists_mem_support_forall_mem_support_imp_eq B
    ⟨_,mem_filter.mpr ⟨hit i,(w i).end_mem_support⟩⟩
  choose tip inB on first using shortest
  exact ⟨⟨tip,inB,fun i => (w i).takeUntil (tip i) (on i),fun i => (valid i).takeUntil (on i),
    fun i z hz zb => first i z zb hz,fun i j ne z hi hj => both i j ne z
    ((w i).support_takeUntil_subset_support (on i) hi) ((w j).support_takeUntil_subset_support (on j) hj)⟩⟩

end DistinctCycleLengths.RigidApex
