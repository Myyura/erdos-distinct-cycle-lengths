module
public import DistinctCycleLengths.RigidEdgePairs
public import DistinctCycleLengths.StructureTransferEmbedding

/-! Path supply after removing two edges at a common vertex in a
3-connected simple graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Structure TwoTrees
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

private abbrev twoCut (v u w : V) := H.deleteEdges {s(v,u),s(v,w)}

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem safeOff {v u w i j : V} (iv : i≠v) (jv : j≠v) (a : H.Adj i j) :
    (twoCut H v u w).Adj i j := by
  apply deleteEdges_adj.mpr ⟨a,?_⟩
  intro inc
  have eq : s(i,j)=s(v,u) ∨ s(i,j)=s(v,w) := inc
  rcases eq with eq|eq <;> rcases Sym2.eq_iff.mp eq with h|h <;> first | exact iv h.1 | exact jv h.2

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem safeSpoke {v u w z : V} (zu : z≠u) (zw : z≠w) (a : H.Adj v z) :
    (twoCut H v u w).Adj v z := by
  apply deleteEdges_adj.mpr ⟨a,?_⟩
  intro inc
  have eq : s(v,z)=s(v,u) ∨ s(v,z)=s(v,w) := inc
  exact eq.elim (fun e => zu (Sym2.congr_right.mp e)) (fun e => zw (Sym2.congr_right.mp e))

private theorem twoCut_connected (rigid : VertexConnectivity H 3) (v u w : V) (deg : 4≤H.degree v) :
    VertexConnectivity (twoCut H v u w) 2 := by
  refine ⟨by have := rigid.1;omega,?_⟩
  intro r hr c col x hx y hy
  have cover : (insert u (insert w r)).card < (H.neighborFinset v).card := by
    have := card_insert_le w r
    have := card_insert_le u (insert w r)
    rw [H.card_neighborFinset_eq_degree]; omega
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card cover
  have zv : v≠z := (H.mem_neighborFinset _ _ |>.mp hz).ne
  obtain ⟨zu,zw,zr⟩ : z≠u ∧ z≠w ∧ z∉r := by simpa using out
  have mid (p : V) (pr : p∉r) : c p=c z := by
    by_cases eq : p=v
    · subst p; exact col v pr z zr (safeSpoke H zu zw ((H.mem_neighborFinset ..).mp hz))
    · apply rigid.2 (insert v r) (by have := card_insert_le v r;omega) c _ p (by simp [eq,pr]) z (by simp [zv.symm,zr])
      intro i hi j hj a
      obtain ⟨iv,ir⟩ : i≠v ∧ i∉r := by simpa using hi
      obtain ⟨jv,jr⟩ : j≠v ∧ j∉r := by simpa using hj
      exact col i ir j jr (safeOff H iv jv a)
  exact (mid x hx).trans (mid y hy).symm

private theorem twoCut_edges (v u w : V) :
    H.edgeFinset.card≤(twoCut H v u w).edgeFinset.card+2 := by
  let R := twoCut H v u w
  have cover : H.edgeFinset⊆R.edgeFinset∪{s(v,u),s(v,w)} := by
    intro e he
    by_cases eq : e=s(v,u) ∨ e=s(v,w)
    · exact mem_union_right _ (by simpa using eq)
    · apply mem_union_left _ (R.mem_edgeFinset.mpr ?_)
      rw [show R.edgeSet=H.edgeSet\{s(v,u),s(v,w)} from edgeSet_deleteEdges ..]
      exact ⟨H.mem_edgeFinset.mp he,eq⟩
  have size := (card_le_card cover).trans (card_union_le ..)
  have small := card_insert_le s(v,u) ({s(v,w)} : Finset (Sym2 V))
  rw [card_singleton] at small
  change _≤R.edgeFinset.card+2; omega

private def offInto (v u w : V) : EndpointEmbedding (ends (Deleted H v)) (ends (twoCut H v u w)) := by
  let Y := Deleted H v
  let R := twoCut H v u w
  let edge (e : Y.edgeSet) : R.edgeSet := ⟨Sym2.map Subtype.val e.val,by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ a b => exact safeOff H a.property b.property he⟩
  refine ⟨⟨edge,fun _ _ eq => Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg (fun e : R.edgeSet => e.val) eq))⟩,
    Function.Embedding.subtype _,?_⟩
  intro e
  have eq := congrArg (Sym2.map (fun j : Off v => j.val)) e.val.out_eq
  exact Sym2.mk_eq_mk_iff.mp (eq.trans (edge e).val.out_eq.symm)

/-- At least s-1 distinct simple paths remain between the other ends of
two deleted spokes of a rigid skeleton of rank s. -/
theorem paths_after_two_spokes (rigid : VertexConnectivity H 3) (v u w : V)
    (uv : H.Adj v u) (wv : H.Adj v w) (ne : u≠w) :
    let R := H.deleteEdges {s(v,u),s(v,w)}
    sizeRank H-1≤(univ.filter (PathSet (ends R) u w)).card := by
  let R := twoCut H v u w
  change _≤(univ.filter (PathSet (ends R) u w)).card
  by_cases large : 4≤H.degree v
  · have paths := simple_paths_lower R (twoCut_connected H rigid v u w large) ne
    have count := twoCut_edges H v u w
    change _≤R.edgeFinset.card+2 at count
    unfold sizeRank
    omega
  · let Y := Deleted H v
    let i : Off v := ⟨u,uv.ne.symm⟩
    let j : Off v := ⟨w,wv.ne.symm⟩
    have ij : i≠j := fun eq => ne (congrArg Subtype.val eq)
    let L := offInto H v u w
    let S := univ.filter (PathSet (ends Y) i j)
    let T := univ.filter (PathSet (ends R) u w)
    have bound := simple_paths_lower Y (vertexConnectivity_delete (k:=2) H rigid v) ij
    have map : S.card≤T.card := by
      let : DecidableEq R.edgeSet := Classical.decEq _
      apply card_le_card_of_injOn (fun s => s.map L.edge) _ (fun _ _ _ _ eq => Finset.map_injective _ eq)
      intro s hs
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      have hp := (L.openTransfer i j).paths ij ne s (mem_filter.mp hs).2
      have eq : s.biUnion (L.openTransfer i j).group=s.map L.edge := by
        ext e
        simp only [mem_biUnion,mem_map]
        change (∃ a∈s,e∈({L.edge a} : Finset _)) ↔ _
        simp only [mem_singleton,eq_comm (a:=e)]
      change PathSet (ends R) u w (s.map L.edge)
      rw [←eq]
      exact hp
    change _≤S.card at bound
    change _≤T.card
    have rank := rank_delete H v
    rw [rank_eq_cast H rigid] at rank
    change (Y.edgeFinset.card:ℤ)-Fintype.card (Off v)+1=_ at rank
    omega

end DistinctCycleLengths.RigidApex
