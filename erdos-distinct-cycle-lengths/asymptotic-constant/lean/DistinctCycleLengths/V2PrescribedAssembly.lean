module

public import DistinctCycleLengths.V2PrescribedDeletion
public import DistinctCycleLengths.Assembly

/-! Bridge attachment after clearing the spectrum of a prescribed graph.
The resulting graph includes an induced copy of that graph. The edge bound
here uses the extremal value at the order of the host before attachment. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset SimpleGraph
open scoped Classical BigOperators
noncomputable section

/-- A bridge between disjoint spectra keeps induced copies of both graphs. -/
theorem attach_disjoint_spectra {n v : ℕ} {B : SimpleGraph (Fin n)} {H : SimpleGraph (Fin v)}
    (conn : B.Connected) (hH : H.Connected) (dB : DistinctLengths B) (dh : DistinctLengths H)
    (dis : Disjoint (cycleLengths B) (cycleLengths H)) :
    ∃ A : SimpleGraph (Fin (n+v)), A.Connected ∧ DistinctLengths A ∧
      Nonempty (B ↪g A) ∧ Nonempty (H ↪g A) ∧ edgeCount A = edgeCount B + edgeCount H + 1 := by
  classical
  obtain ⟨u⟩ := conn.nonempty
  obtain ⟨w⟩ := hH.nonempty
  let S := (B ⊕g H) ⊔ edge (.inl u) (.inr w)
  let iso := Iso.map finSumFinEquiv S
  let A := S.map finSumFinEquiv
  obtain ⟨hc,hd⟩ := bridge_assembly (u := u) (v := w) conn hH dB dh dis
  let left : B ↪g S :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_rel_iff' := by intro x y; simp [S,edge,sup_adj] }
  let right : H ↪g S :=
    { toFun := Sum.inr
      inj' := Sum.inr_injective
      map_rel_iff' := by intro x y; simp [S,edge,sup_adj] }
  refine ⟨A,iso.connected_iff.mp hc,distinctLengths_pullback iso.symm.toHom iso.symm.injective hd,
    ⟨iso.toEmbedding.comp left⟩,⟨iso.toEmbedding.comp right⟩,?_⟩
  have hsum := Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := B) (H := H))
  rw [Fintype.card_sum] at hsum
  have hjoin := (B ⊕g H).card_edgeFinset_sup_edge (not_adj_sum_inl_inr u w) (by simp)
  have mapped : edgeCount A = S.edgeFinset.card := by
    simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
    exact Nat.card_congr iso.symm.mapEdgeSet
  have count {a : ℕ} (F : SimpleGraph (Fin a)) : edgeCount F = F.edgeFinset.card := by
    simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
  simp only [← edgeFinset_card] at hsum
  change S.edgeFinset.card = _ at hjoin
  rw [mapped,hjoin,count B,count H,hsum]

/-- Clearing every length of H costs one unit per short prescribed cycle
in addition to the uniform long-cycle estimate. -/
theorem clear_for_attachment {n v : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (dG : DistinctLengths G) (H : SimpleGraph (Fin v)) (s T : ℝ) (hs : 0 < s) (hT : 1 < T) :
    ∃ B ≤ G, B.Connected ∧ DistinctLengths B ∧ Disjoint (cycleLengths B) (cycleLengths H) ∧
      (edgeCount G : ℝ) - edgeCount B ≤
        (edgeCount G:ℝ)*(2*Real.log T/(s*T)) + (1+s*T/(2*Real.log T))/T^2 +
          ((cycleSets H).filter (fun C => (C.card:ℝ) < s*T)).card := by
  classical
  let short := (cycleSets H).filter (fun C => (C.card:ℝ) < s*T)
  let forbidden := short.image card
  have fc : forbidden.card ≤ short.card := card_image_le
  obtain ⟨B,sub,conn,dB,avoid,cost⟩ := clear_long_at_scale hG dG s T hs hT forbidden
  have dis : Disjoint (cycleLengths B) (cycleLengths H) := by
    apply Set.disjoint_left.mpr
    rintro k ⟨i,p,hp,rfl⟩ ⟨j,r,hr,eq⟩
    have hCp := (mem_cycleSets B).mpr ⟨i,p,hp,rfl⟩
    have hCr := (mem_cycleSets H).mpr ⟨j,r,hr,rfl⟩
    have c : r.edges.toFinset.card = p.edges.toFinset.card := by
      simpa only [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
        List.toFinset_card_of_nodup hr.isTrail.edges_nodup,Walk.length_edges] using eq
    obtain ⟨small,absent⟩ := avoid _ hCp
    exact absent (mem_image.mpr ⟨_,mem_filter.mpr ⟨hCr,c ▸ small⟩,c⟩)
  refine ⟨B,sub,conn,dB,dis,cost.trans ?_⟩
  exact add_le_add le_rfl (Nat.cast_le.mpr fc)

theorem prescribed_attachment {n v : ℕ} (hn : 0 < n) (H : SimpleGraph (Fin v))
    (hH : H.Connected) (dh : DistinctLengths H) (s T : ℝ) (hs : 0 < s) (hT : 1 < T) :
    ∃ A : SimpleGraph (Fin (n+v)), A.Connected ∧ DistinctLengths A ∧ Nonempty (H ↪g A) ∧
      (extremalEdges n : ℝ) + edgeCount H + 1 - edgeCount A ≤
      (extremalEdges n:ℝ)*(2*Real.log T/(s*T)) + (1+s*T/(2*Real.log T))/T^2 +
        ((cycleSets H).filter (fun C => (C.card:ℝ) < s*T)).card := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨G,dG,maximal⟩ := extremal_attained n
  obtain ⟨B,_,conn,dB,sep,cost⟩ := clear_for_attachment (extremal_connected dG maximal) dG H s T hs hT
  obtain ⟨A,hA,dA,_,copy,size⟩ := attach_disjoint_spectra conn hH dB dh sep
  refine ⟨A,hA,dA,copy,?_⟩
  rw [size]
  push_cast
  rw [maximal] at cost
  linarith

/-- Add one vertex at a time by a pendant edge. The host, and hence any
prescribed induced copy in it, remains an induced subgraph. -/
theorem pad_induced_copy {a n : ℕ} (ha : a ≤ n) {G : SimpleGraph (Fin a)}
    (hg : G.Connected) (hd : DistinctLengths G) :
    ∃ B : SimpleGraph (Fin n), B.Connected ∧ DistinctLengths B ∧ Nonempty (G ↪g B) ∧
      edgeCount B + a = edgeCount G + n := by
  induction n,ha using Nat.le_induction with
  | base => exact ⟨G,hg,hd,⟨RelEmbedding.refl _⟩,rfl⟩
  | succ b hab ih =>
    obtain ⟨B,conn,dh,⟨i⟩,count⟩ := ih
    let H : SimpleGraph (Fin 1) := ⊥
    have ac : H.IsAcyclic := isAcyclic_bot
    have hc : H.Connected := connected_bot_iff.mpr ⟨inferInstance,inferInstance⟩
    have ds : Disjoint (cycleLengths B) (cycleLengths H) :=
      Set.disjoint_left.mpr (fun _ _ ⟨_,p,hp,_⟩ => ac p hp)
    obtain ⟨K,hk,dk,⟨j⟩,_,size⟩ := attach_disjoint_spectra conn hc dh (distinctLengths_of_acyclic ac) ds
    have zero : edgeCount H = 0 := by simp [H,edgeCount]
    exact ⟨K,hk,dk,⟨j.comp i⟩,by omega⟩

/-- Following any rank-controlled reduction to q vertices, attach H and
pad to the requested order n. The exact edge accounting charges only the
changes in rank at fixed order. -/
theorem attach_after_reduction {q n v : ℕ} {K : SimpleGraph (Fin q)} {H : SimpleGraph (Fin v)}
    (hk : K.Connected) (dk : DistinctLengths K) (hH : H.Connected) (dh : DistinctLengths H)
    (sep : Disjoint (cycleLengths K) (cycleLengths H)) (space : q+v ≤ n) :
    ∃ A : SimpleGraph (Fin n), A.Connected ∧ DistinctLengths A ∧ Nonempty (H ↪g A) ∧
      edgeCount A + (q+v) = edgeCount K + edgeCount H + 1 + n := by
  obtain ⟨B,hb,db,_,⟨i⟩,bsize⟩ := attach_disjoint_spectra hk hH dk dh sep
  obtain ⟨A,ha,da,⟨j⟩,asize⟩ := pad_induced_copy space hb db
  exact ⟨A,ha,da,⟨j.comp i⟩,by omega⟩


end
end DistinctCycleLengths.V2
