module
public import DistinctCycleLengths.Extremal

@[expose] public section
namespace DistinctCycleLengths
open SimpleGraph
open scoped Classical

/-- Distinct lengths pull back along an injective graph homomorphism. -/
theorem distinctLengths_pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (h : DistinctLengths H) : DistinctLengths G := by
  intro v w p q hp hq hl
  have eq := h (p.map f) (q.map f) (hp.map hf) (hq.map hf) (by simpa)
  exact (Sym2.map.injective hf).image_injective (by simpa only [Walk.edgeSet_map] using eq)

theorem distinctLengths_map {V W : Type*} {G : SimpleGraph V} (f : V ↪ W)
    (h : DistinctLengths G) : DistinctLengths (G.map f) := by
  let H := G.map f
  let A := Set.range f
  let iso := (Embedding.map f G).isoInduceRange
  have hA : DistinctLengths (H.induce A) := distinctLengths_pullback iso.symm.toHom iso.symm.injective h
  have inside {u : W} (p : H.Walk u u) (hp : p.IsCycle) : ∀ x ∈ p.support, x ∈ A := by
    intro x hx
    have active : x ∈ H.support := (mem_support_iff_not_isIsolated ..).mpr
      (fun hi => hp.not_nil (p.nil_of_isIsolated_of_mem_support hi hx))
    rw [support_map] at active
    exact Set.image_subset_range _ _ active
  intro v w p q hp hq hl
  let pp := p.induce A (inside p hp)
  let qq := q.induce A (inside q hq)
  let emb := (Embedding.induce A (G := H)).toHom
  have ep : pp.map emb = p := Walk.map_induce ..
  have eq : qq.map emb = q := Walk.map_induce ..
  have cp : pp.IsCycle := Walk.IsCycle.of_map (ep ▸ hp)
  have cq : qq.IsCycle := Walk.IsCycle.of_map (eq ▸ hq)
  have len : pp.length = qq.length := by
    exact (Walk.length_map emb pp).symm.trans ((congrArg Walk.length ep).trans
      (hl.trans ((congrArg Walk.length eq.symm).trans (Walk.length_map emb qq))))
  have edgeEq := hA pp qq cp cq len
  exact (congrArg Walk.edgeSet ep.symm).trans ((Walk.edgeSet_map emb pp).trans
    ((congrArg (Set.image (Sym2.map emb)) edgeEq).trans
    ((Walk.edgeSet_map emb qq).symm.trans (congrArg Walk.edgeSet eq))))

theorem extremalEdges_succ {n : ℕ} (hn : 0 < n) :
    extremalEdges n + 1 ≤ extremalEdges (n+1) := by
  obtain ⟨G,hd,hsize⟩ := extremal_attained n
  let f : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
  let v : Fin n := ⟨0,hn⟩
  let u := Fin.last n
  let H := G.map f
  have hne : u ≠ f v := Ne.symm (Fin.ne_of_lt (Fin.castSucc_lt_last v))
  have notR : ¬H.Reachable u (f v) := by
    apply not_reachable_of_neighborSet_left_eq_empty hne
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨x,_,_,hx,_⟩ := (map_adj f G _ _).mp hw
    exact (Fin.ne_of_lt (Fin.castSucc_lt_last x)) hx
  have hlt := lt_sup_edge H u (f v) hne (fun h => notR h.reachable)
  have hc := edgeCount_strictMono hlt
  have hH : edgeCount H = edgeCount G := by
    simp only [edgeCount, H, edgeFinset_card, ← Nat.card_eq_fintype_card]
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using card_edgeFinset_map f G
  have he := edgeCount_le_extremalEdges (distinctLengths_join notR (distinctLengths_map f hd))
  omega

theorem pad_surplus {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    extremalEdges a + (n-a) ≤ extremalEdges n := by
  induction n,han using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := extremalEdges_succ (n := m) (by omega)
    omega

end DistinctCycleLengths
