module
public import DistinctCycleLengths.V2LargeGirth
public import DistinctCycleLengths.V2ConnectedExtension

/-! Finding low-cost sets of vertices to delete. In a graph of minimum degree
two, the total degree at vertices of degree greater than two is at most six
times the cycle rank. Connected runs of degree-two vertices can be removed at
a cost of at most one extra edge, including when both ends join the same vertex. -/
@[expose] public section
namespace DistinctCycleLengths.V2.VertexChunks
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def touched (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) :=
  U.biUnion (fun v => G.incidenceFinset v)

omit [Fintype V] [DecidableEq V] in
private theorem crossing_walk {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (P : V → Prop) (hu : P u) (hv : ¬ P v) : ∃ x y, P x ∧ ¬ P y ∧ G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v e p ih =>
    by_cases hw : P w
    · exact ih hw hv
    · exact ⟨u,w,hu,hw,e⟩

omit [Fintype V] [DecidableEq V] in
private theorem crossing {G : SimpleGraph V} (h : G.Reachable u v)
    (P : V → Prop) (hu : P u) (hv : ¬ P v) : ∃ x y, P x ∧ ¬ P y ∧ G.Adj x y :=
  crossing_walk h.some P hu hv

def twoGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ G.degree x = 2 ∧ G.degree y = 2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Growing the deleted set through adjacent vertices ensures that its
second and subsequent vertices each remove at most one further edge. -/
theorem choose_chunk {G : SimpleGraph V} (c : (twoGraph G).ConnectedComponent)
    {k : ℕ} (hk : 0 < k) (large : k < c.supp.toFinset.card) :
    ∃ U : Finset V, U.card = k ∧ (touched G U).card ≤ k+1 := by
  have grow (l : ℕ) (pos : 0<l) (lt : l < c.supp.toFinset.card) :
      ∃ U : Finset V, (U : Set V) ⊆ c.supp ∧ U.card = l ∧ (touched G U).card ≤ l+1 := by
    induction l with
    | zero => omega
    | succ l ih =>
      by_cases z : l=0
      · subst l
        obtain ⟨x,hx⟩ := c.nonempty_supp
        have big : 1 < c.supp.toFinset.card := lt
        obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp big
        have other : ∃ y ∈ c.supp, x ≠ y := by
          by_cases e : x=a
          · exact ⟨b,by simpa using hb,e ▸ ne⟩
          · exact ⟨a,by simpa using ha,e⟩
        obtain ⟨y,hy,hxy⟩ := other
        have reach : (twoGraph G).Reachable x y := ConnectedComponent.eq.mp
          ((c.mem_supp_iff x).mp hx |>.trans ((c.mem_supp_iff y).mp hy).symm)
        obtain ⟨p,q,ep,_,ed⟩ := crossing reach (·=x) rfl (Ne.symm hxy)
        have deg : G.degree x = 2 := ep ▸ ed.2.1
        exact ⟨{x},by simpa using hx,by simp,by simp [touched,G.card_incidenceFinset_eq_degree,deg]⟩
      · obtain ⟨U,hU,card,bill⟩ := ih (by omega) (by omega)
        have nU : U.Nonempty := card_pos.mp (by omega)
        have strict : U ⊂ c.supp.toFinset :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => by simpa using hU hx,fun he => by
            rw [he] at card; omega⟩
        obtain ⟨y,hy,hyU⟩ := exists_of_ssubset strict
        obtain ⟨x,hx⟩ := nU
        have reach : (twoGraph G).Reachable x y := ConnectedComponent.eq.mp
          (((c.mem_supp_iff x).mp (hU hx)).trans ((c.mem_supp_iff y).mp (by simpa using hy)).symm)
        obtain ⟨p,q,hp,hq,ed⟩ := crossing reach (· ∈ U) hx hyU
        have cq : q ∈ c.supp := (c.mem_supp_iff q).mpr
          ((ConnectedComponent.connectedComponentMk_eq_of_adj ed).symm.trans ((c.mem_supp_iff p).mp (hU hp)))
        have eG := ed.1
        have old : s(p,q) ∈ touched G U := mem_biUnion.mpr ⟨p,hp,
          G.mem_incidenceFinset.mpr ⟨eG,by simp⟩⟩
        have new : s(p,q) ∈ G.incidenceFinset q := G.mem_incidenceFinset.mpr ⟨eG,by simp⟩
        have overlap := card_pos.mpr (show ((G.incidenceFinset q) ∩ touched G U).Nonempty from
          ⟨_,mem_inter.mpr ⟨new,old⟩⟩)
        have eq := card_union_add_card_inter (G.incidenceFinset q) (touched G U)
        rw [G.card_incidenceFinset_eq_degree,ed.2.2] at eq
        refine ⟨insert q U,?_,by simp [hq,card],?_⟩
        · intro a ha
          rcases mem_insert.mp ha with rfl|ha
          · exact cq
          · exact hU ha
        · rw [touched,biUnion_insert]
          change #(G.incidenceFinset q ∪ touched G U) ≤ _
          omega
  obtain ⟨U,_,h₁,h₂⟩ := grow k hk large
  exact ⟨U,h₁,h₂⟩

private theorem branch_budgets {n R : ℕ} (G : SimpleGraph (Fin n))
    (deg : ∀ x, 2 ≤ G.degree x) (rk : rank G ≤ R) :
    let X := univ.filter (fun v => 2 < G.degree v)
    X.card ≤ 2*R ∧ ∑ v ∈ X, G.degree v ≤ 6*R := by
  let X := univ.filter (fun v => 2 < G.degree v)
  let Y := univ \ X
  have split : ∑ v ∈ X, G.degree v + ∑ v ∈ Y, G.degree v = 2*edgeCount G := by
    rw [add_comm,Finset.sum_sdiff (subset_univ X),G.sum_degrees_eq_twice_card_edges]
    rfl
  have eqY : ∑ v ∈ Y, G.degree v = Y.card*2 := by
    rw [show Y.card*2 = ∑ _ ∈ Y, 2 from by simp]
    apply sum_congr rfl
    intro v hv
    have low : ¬ 2 < G.degree v := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_antisymm (le_of_not_gt low) (deg v)
  have xsum : X.card*3 ≤ ∑ v ∈ X, G.degree v := by
    rw [show X.card*3 = ∑ _ ∈ X, 3 from by simp]
    exact sum_le_sum fun v hv => (mem_filter.mp hv).2
  have cards : Y.card + X.card = n := by
    simpa only [Y,card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ X)
  change edgeCount G+1-n ≤ R at rk
  change X.card ≤ 2*R ∧ ∑ v ∈ X, G.degree v ≤ 6*R
  omega

/-- The degree-two components which are not singletons collectively cover
all but a number of vertices controlled by the rank. -/
theorem big_component {n R L : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (deg : ∀ x, 2 ≤ G.degree x) (rk : rank G ≤ R) (size : (8*R+1)*L < n) :
    ∃ c : (twoGraph G).ConnectedComponent, L < c.supp.toFinset.card := by
  classical
  let J := twoGraph G
  let X := univ.filter (fun v => 2 < G.degree v)
  let near := X.biUnion (fun v => G.neighborFinset v)
  let z := hc.nonempty.some
  let S := insert z (X ∪ near)
  have budgets := branch_budgets G deg rk
  have near_size : near.card ≤ ∑ v ∈ X, G.degree v := by
    simpa only [near,G.card_neighborFinset_eq_degree] using
      (card_biUnion_le (s := X) (t := fun v => G.neighborFinset v))
  have ssize : S.card ≤ 8*R+1 := by
    have h₁ := card_insert_le z (X ∪ near)
    have h₂ := card_union_le X near
    change X.card ≤ 2*R ∧ ∑ v ∈ X, G.degree v ≤ 6*R at budgets
    unfold S
    omega
  let := Fintype.ofFinite J.ConnectedComponent
  have hit (c : J.ConnectedComponent) : ∃ u ∈ S, J.connectedComponentMk u=c := by
    by_cases h : z ∈ c.supp
    · exact ⟨z,mem_insert_self ..,(c.mem_supp_iff _).mp h⟩
    obtain ⟨x,hx⟩ := c.nonempty_supp
    obtain ⟨p,q,hp,hq,adj⟩ := crossing (hc.preconnected x z) (· ∈ c.supp) hx h
    have member : p ∈ X ∪ near := by
      by_cases pX : p ∈ X
      · exact mem_union_left _ pX
      apply mem_union_right
      have qX : q ∈ X := by
        by_contra qbad
        have p2 : G.degree p = 2 := le_antisymm (le_of_not_gt fun v => pX (mem_filter.mpr ⟨mem_univ _,v⟩)) (deg p)
        have q2 : G.degree q = 2 := le_antisymm (le_of_not_gt fun v => qbad (mem_filter.mpr ⟨mem_univ _,v⟩)) (deg q)
        have joined : J.Adj p q := ⟨adj,p2,q2⟩
        exact hq ((c.mem_supp_iff _).mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj joined).symm.trans
          ((c.mem_supp_iff _).mp hp)))
      exact mem_biUnion.mpr ⟨q,qX,(G.mem_neighborFinset _ _).mpr adj.symm⟩
    exact ⟨p,mem_insert_of_mem member,(c.mem_supp_iff _).mp hp⟩
  have cover : (univ : Finset J.ConnectedComponent) ⊆ S.image J.connectedComponentMk := by
    intro c _
    exact mem_image.mpr (hit c)
  have count : Fintype.card J.ConnectedComponent ≤ 8*R+1 := by
    simpa only [card_univ] using (card_le_card cover).trans (card_image_le.trans ssize)
  by_contra! bad
  have fiber (c : J.ConnectedComponent) :
      (univ.filter (fun v => J.connectedComponentMk v = c)).card ≤ L := by
    have eq : univ.filter (fun v => J.connectedComponentMk v = c) = c.supp.toFinset := by
      ext v
      simp [ConnectedComponent.mem_supp_iff]
    rw [eq]
    exact bad c
  have sumSize := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
    (t := (univ : Finset J.ConnectedComponent)) (f := J.connectedComponentMk) (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_fin] at sumSize
  have sumBound := sum_le_sum (s := (univ : Finset J.ConnectedComponent)) (fun c _ => fiber c)
  rw [sum_const,nsmul_eq_mul,card_univ] at sumBound
  exact size.not_ge (sumSize.trans_le (sumBound.trans (Nat.mul_le_mul_right L count)))

end
end DistinctCycleLengths.V2.VertexChunks
