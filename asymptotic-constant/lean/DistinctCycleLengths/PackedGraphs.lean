module
public import DistinctCycleLengths.Assembly
public import DistinctCycleLengths.MetricSubdivision

/-! Concrete simple graphs obtained from the outcome of a length-slot
matching. The disjoint copies can be joined by bridges: each copy has
positive rank, so its order fits in its edge budget. -/
@[expose] public section
namespace DistinctCycleLengths
open SimpleGraph Finset
open scoped Classical

structure Piece where
  n : ℕ
  graph : SimpleGraph (Fin n)
  connected : graph.Connected
  distinct : DistinctLengths graph

namespace Piece
def lengths (A : Piece) := cycleLengths A.graph

theorem join (A B : Piece) (sep : Disjoint A.lengths B.lengths) :
    ∃ H : Piece, H.n = A.n+B.n ∧ rank H.graph = rank A.graph + rank B.graph ∧
      H.lengths = A.lengths ∪ B.lengths := by
  obtain ⟨u⟩ := A.connected.nonempty
  obtain ⟨v⟩ := B.connected.nonempty
  let S := (A.graph ⊕g B.graph) ⊔ edge (.inl u) (.inr v)
  let iso := Iso.map finSumFinEquiv S
  obtain ⟨hc,hd⟩ := bridge_assembly (u := u) (v := v) A.connected B.connected A.distinct B.distinct sep
  let H : Piece := ⟨_, S.map finSumFinEquiv, iso.connected_iff.mp hc,
    distinctLengths_pullback iso.symm.toHom iso.symm.injective hd⟩
  refine ⟨H,rfl,?_,?_⟩
  · have hsum := Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := A.graph) (H := B.graph))
    rw [Fintype.card_sum] at hsum
    have hj := (A.graph ⊕g B.graph).card_edgeFinset_sup_edge (not_adj_sum_inl_inr u v) (by simp)
    have mapped : edgeCount H.graph = S.edgeFinset.card := by
      simp only [edgeCount, edgeFinset_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr iso.symm.mapEdgeSet
    have count (T : Piece) : edgeCount T.graph = T.graph.edgeFinset.card := by
      simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
    have a := rank_eq_of_connected A.connected
    have b := rank_eq_of_connected B.connected
    have h := rank_eq_of_connected H.connected
    rw [mapped] at h
    rw [count] at a b
    simp only [← edgeFinset_card] at hsum
    change S.edgeFinset.card = _ at hj
    change (rank H.graph : ℝ) = (S.edgeFinset.card : ℝ)+1-(A.n+B.n : ℕ) at h
    push_cast at h
    exact_mod_cast (show (rank H.graph : ℝ) = rank A.graph + rank B.graph by
      have c : (S.edgeFinset.card : ℝ) = A.graph.edgeFinset.card + B.graph.edgeFinset.card + 1 := by
        exact_mod_cast (show S.edgeFinset.card = A.graph.edgeFinset.card + B.graph.edgeFinset.card+1 by omega)
      linarith)
  · have h : H.lengths = cycleLengths S := (cycleLengths_pullback iso.symm.toHom iso.symm.injective).antisymm
      (cycleLengths_pullback iso.toHom iso.injective)
    rw [h]; unfold S
    rw [cycleLengths_bridge (not_reachable_sum_inl_inr u v),cycleLengths_sum]
    rfl

/-- Assemble a nonempty finite matching of pieces, with exact vertex and rank counts. -/
theorem assemble {E : Type*} (fragment : E → Piece) (M : Finset E) (hne : M.Nonempty)
    (sep : Set.Pairwise (M : Set E) (fun e f => Disjoint (fragment e).lengths (fragment f).lengths)) :
    ∃ H : Piece, H.n = ∑ e ∈ M, (fragment e).n ∧
      rank H.graph = ∑ e ∈ M, rank (fragment e).graph ∧
      H.lengths = ⋃ e ∈ M, (fragment e).lengths := by
  induction M using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with eq|ne
    · subst S
      exact ⟨fragment a,by simp,by simp,by simp⟩
    · obtain ⟨H,hN,hR,hL⟩ := ih ne (sep.mono (by exact Finset.coe_subset.mpr (subset_insert a S)))
      have dis : Disjoint (fragment a).lengths H.lengths := by
        rw [hL]
        refine Set.disjoint_left.mpr fun x hx hy => ?_
        obtain ⟨e,he,hs⟩ := Set.mem_iUnion₂.mp hy
        exact Set.disjoint_left.mp (sep (mem_insert_self ..) (mem_insert_of_mem he) (ne_of_mem_of_not_mem he ha).symm) hx hs
      obtain ⟨K,hkN,hkR,hkL⟩ := join (fragment a) H dis
      refine ⟨K,?_,?_,?_⟩
      · simpa [ha,hN] using hkN
      · simpa [ha,hR] using hkR
      · simpa [hL] using hkL

end Piece

namespace Mesh.Subdivision
variable {m n : ℕ}

/-- The labelled subdivision gives a legal concrete simple graph whenever its
edge labels are simple and its projected cycle lengths are distinct. -/
theorem subdivision_model (G : Edges m n) (d : Fin m → ℕ)
    (hl : ∀ e, (unitGraph G d e).1 ≠ (unitGraph G d e).2)
    (hi : Function.Injective (edgeLabel (unitGraph G d)))
    (inj : Set.InjOn (fun c => ∑ e ∈ c, (d e+1)) (cycles G : Set (Finset (Fin m)))) :
    let H := simpleModel (unitGraph G d)
    edgeCount H = ∑ e, (d e+1) ∧ DistinctLengths H ∧
      cycleLengths H ⊆ (↑((cycles G).image (fun c => ∑ e ∈ c, (d e+1))) : Set ℕ) := by
  let T := unitGraph G d
  let H := simpleModel T
  let f := labelledCycleEquiv G d
  have hcount : edgeCount H = Fintype.card (Seg d) := by
    have eq : H.edgeFinset = univ.image (edgeLabel T) := by
      ext e
      simp [H,mem_edgeFinset,model_edgeSet T hl,Set.mem_range]
    rw [edgeCount,eq,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have cardinj : Set.InjOn (fun s : Finset (Fin (Fintype.card (Seg d))) => s.card) ↑(cycles T) := by
    intro a ha b hb hcard
    obtain ⟨u,hu⟩ := f.surjective ⟨a,ha⟩
    obtain ⟨v,hv⟩ := f.surjective ⟨b,hb⟩
    have uu := labelledCycle_length G d u
    have vv := labelledCycle_length G d v
    change (f u).val.card = _ at uu
    change (f v).val.card = _ at vv
    rw [hu] at uu
    rw [hv] at vv
    have eq : u = v := Subtype.ext (inj u.property v.property (uu.symm.trans (hcard.trans vv)))
    exact congrArg Subtype.val (hu.symm.trans ((congrArg f eq).trans hv))
  have decode {v : Fin (Fintype.card (Node (Fin n) d))} (p : H.Walk v v) (hp : p.IsCycle) :
      let s := sourceLabels T p.edges.toFinset
      s ∈ cycles T ∧ s.card = p.length ∧ s.image (edgeLabel T) = p.edges.toFinset := by
    let S := p.edges.toFinset
    have sub : S ⊆ H.edgeFinset := fun _ he => mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have im := image_sourceLabels T hl sub
    refine ⟨sourceLabels_cycle T hl hi ((mem_cycleSets _).mpr ⟨_,p,hp,rfl⟩),?_,im⟩
    rw [← card_image_of_injective _ hi,im,List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges]
  have leg : DistinctLengths H := by
    intro u v p q hp hq eq
    obtain ⟨pC,pl,pi'⟩ := decode p hp
    obtain ⟨qC,ql,qi⟩ := decode q hq
    have same := cardinj pC qC (pl.trans (eq.trans ql.symm))
    rw [← Walk.coe_edges_toFinset,← Walk.coe_edges_toFinset,← pi',← qi,same]
  refine ⟨hcount.trans (full_edge_count d),leg,?_⟩
  rintro t ⟨v,p,hp,rfl⟩
  obtain ⟨h,plen,_⟩ := decode p hp
  obtain ⟨c,hc⟩ := f.surjective ⟨_,h⟩
  have hlen := labelledCycle_length G d c
  change (f c).val.card = _ at hlen
  rw [hc] at hlen
  exact mem_image.mpr ⟨c,c.property,hlen.symm.trans plen⟩

/-- Every cycle of the simple subdivision projects to a labelled source cycle
of its observed total length. Distinct source totals make the graph legal. -/
theorem subdivided_piece (G : Edges m n) (conn : connectedOn G univ univ = true)
    (d : Fin m → ℕ) (hd : ∀ e, 2 ≤ d e)
    (inj : Set.InjOn (fun c => ∑ e ∈ c, (d e+1)) (cycles G : Set (Finset (Fin m)))) :
    ∃ A : Piece, A.n = n+∑e, d e ∧ edgeCount A.graph = ∑e, (d e+1) ∧
      rank A.graph = m+1-n ∧ A.lengths ⊆ (↑((cycles G).image (fun c => ∑ e ∈ c, (d e+1))) : Set ℕ) := by
  let H := simpleModel (unitGraph G d)
  obtain ⟨hl,hi⟩ := unitGraph_simple G d hd
  obtain ⟨edges,leg,spectrum⟩ := subdivision_model G d hl hi inj
  refine ⟨⟨_,H,unitGraph_connected G d conn,leg⟩,full_vertex_count d,edges,?_,spectrum⟩
  change edgeCount H + 1 - Fintype.card (Node (Fin n) d) = m+1-n
  change edgeCount H = _ at edges
  rw [edges,full_vertex_count,sum_add_distrib]
  simp
  omega

end Mesh.Subdivision
end DistinctCycleLengths
