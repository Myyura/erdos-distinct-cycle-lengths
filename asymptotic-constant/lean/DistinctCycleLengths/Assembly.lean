module
public import DistinctCycleLengths.RankThreshold
public import DistinctCycleLengths.FundamentalCycles
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Assembly by a bridge. This preserves the cycle spectra of the two inputs
and adds their ranks. Cycles of lengths 3 through r+2 give a witness at every rank. -/
@[expose] public section
namespace DistinctCycleLengths
open SimpleGraph Finset
open scoped Classical

def cycleLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {s | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = s}

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def InOneSide {a b : V ⊕ W} (p : (G ⊕g H).Walk a b) : Prop :=
  match a,b,p with
  | .inl u,.inl v,p => ∃ q : G.Walk u v, q.map Embedding.sumInl.toHom = p
  | .inr u,.inr v,p => ∃ q : H.Walk u v, q.map Embedding.sumInr.toHom = p
  | .inl _,.inr _,_ | .inr _,.inl _,_ => False

private theorem inOneSide {a b : V ⊕ W} (p : (G ⊕g H).Walk a b) : InOneSide p := by
  induction p with
  | @nil a =>
    cases a <;> exact ⟨.nil,rfl⟩
  | @cons a b c hab p ih =>
    cases a <;> cases b <;> cases c <;> simp only [InOneSide] at ih ⊢
    all_goals first | contradiction | (obtain ⟨q,rfl⟩ := ih; exact ⟨.cons hab q,rfl⟩)

set_option backward.isDefEq.respectTransparency false in
theorem distinctLengths_sum (hg : DistinctLengths G) (hh : DistinctLengths H)
    (hsep : Disjoint (cycleLengths G) (cycleLengths H)) : DistinctLengths (G ⊕g H) := by
  intro v w p q hp hq hl
  have pp := inOneSide p
  have qq := inOneSide q
  cases v <;> cases w <;> obtain ⟨p,rfl⟩ := pp <;> obtain ⟨q,rfl⟩ := qq <;>
    simp only [Walk.length_map] at hl
  · simp only [Walk.edgeSet_map, hg p q (Walk.IsCycle.of_map hp) (Walk.IsCycle.of_map hq) hl]
  · exact (Set.disjoint_left.mp hsep ⟨_,p,Walk.IsCycle.of_map hp,hl⟩
        ⟨_,q,Walk.IsCycle.of_map hq,rfl⟩).elim
  · exact (Set.disjoint_left.mp hsep ⟨_,q,Walk.IsCycle.of_map hq,hl.symm⟩
        ⟨_,p,Walk.IsCycle.of_map hp,rfl⟩).elim
  · simp only [Walk.edgeSet_map, hh p q (Walk.IsCycle.of_map hp) (Walk.IsCycle.of_map hq) hl]

theorem bridge_assembly {u : V} {v : W} (hg : G.Connected) (hh : H.Connected)
    (dg : DistinctLengths G) (dh : DistinctLengths H)
    (sep : Disjoint (cycleLengths G) (cycleLengths H)) :
    let A := (G ⊕g H) ⊔ edge (.inl u) (.inr v)
    A.Connected ∧ DistinctLengths A :=
  ⟨hg.sum_sup_edge hh, distinctLengths_join (not_reachable_sum_inl_inr u v)
      (distinctLengths_sum dg dh sep)⟩

private theorem cycle_size (k : ℕ) : (cycleGraph (k+3)).edgeFinset.card = k+3 := by
  have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

theorem cycleGraph_only_length (k : ℕ) :
    cycleLengths (cycleGraph (k+3)) = {k+3} ∧ DistinctLengths (cycleGraph (k+3)) := by
  let A := cycleGraph (k+3)
  let c := cycleGraph.cycle k
  have hc : c.IsCycle := cycleGraph.isCycle_cycle
  have U : A.edgeFinset ∈ SpanningTree.unicyclic A := by
    apply (SpanningTree.uni_mem A).mpr
    refine ⟨by intro e; simp only [mem_edgeFinset]; exact id, ?_,cycle_size k⟩
    simpa [SpanningTree.graphOf] using (show A.Connected from cycleGraph_connected)
  have eq {v} (p : A.Walk v v) (hp : p.IsCycle) : p.edges.toFinset = c.edges.toFinset := by
    have mem {v} (q : A.Walk v v) (hq : q.IsCycle) : q.edges.toFinset ∈ cycleSets A :=
      (mem_cycleSets _).mpr ⟨v,q,hq,rfl⟩
    have sub {v} (q : A.Walk v v) : q.edges.toFinset ⊆ A.edgeFinset :=
      fun _ he => mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
    exact SpanningTree.unicyclic_cycle_unique A U (mem p hp) (sub p) (mem c hc) (sub c)
  constructor
  · ext s
    constructor
    · rintro ⟨v,p,hp,rfl⟩
      have h := congrArg card (eq p hp)
      simp only [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
        List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges] at h
      exact h.trans cycleGraph.length_cycle
    · rintro rfl
      exact ⟨0,c,hc,cycleGraph.length_cycle⟩
  · intro v w p q hp hq _
    rw [← Walk.coe_edges_toFinset, ← Walk.coe_edges_toFinset, eq p hp, eq q hq]


theorem cycleLengths_pullback (f : G →g H) (hf : Function.Injective f) :
    cycleLengths G ⊆ cycleLengths H := by
  rintro _ ⟨u,p,hp,rfl⟩
  exact ⟨f u,p.map f,hp.map hf, Walk.length_map ..⟩

set_option backward.isDefEq.respectTransparency false in
theorem cycleLengths_sum : cycleLengths (G ⊕g H) = cycleLengths G ∪ cycleLengths H := by
  ext s
  constructor
  · rintro ⟨v,p,hp,rfl⟩
    have side := inOneSide p
    cases v <;> obtain ⟨p,rfl⟩ := side
    · exact Or.inl ⟨_,p, Walk.IsCycle.of_map hp,(Walk.length_map ..).symm⟩
    · exact Or.inr ⟨_,p, Walk.IsCycle.of_map hp,(Walk.length_map ..).symm⟩
  · let il : G ↪g G ⊕g H := Embedding.sumInl
    let ir : H ↪g G ⊕g H := Embedding.sumInr
    exact fun h => h.elim
      (fun hx => cycleLengths_pullback il.toHom il.injective hx)
      (fun hx => cycleLengths_pullback ir.toHom ir.injective hx)

theorem cycleLengths_bridge {u v : V} (huv : ¬ G.Reachable u v) :
    cycleLengths (G ⊔ edge u v) = cycleLengths G := by
  ext s
  constructor
  · rintro ⟨w,p,hp,rfl⟩
    have bridge := isBridge_sup_edge.mpr (IsBridge.of_not_reachable huv)
    have keep : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he
      have mem := p.edges_subset_edgeSet he
      rw [edgeSet_sup] at mem
      refine mem.elim id (fun hnew => ?_)
      have eq : e = s(u,v) := (edgeSet_edge .. ▸ hnew).1
      subst e
      exact (bridge.notMem_edges_of_isCycle hp he).elim
    exact ⟨w,p.transfer _ keep,hp.transfer _, by simp⟩
  · rintro ⟨w,p,hp,rfl⟩
    exact ⟨w,p.mapLe le_sup_left,hp.mapLe _, by simp⟩

/-- Vertex orders for an explicit chain of disjoint cycles joined by bridges. -/
def cactusOrder : ℕ → ℕ
  | 0 => 1
  | r+1 => cactusOrder r + (r+3)

theorem cactus_witness (r : ℕ) :
    ∃ G : SimpleGraph (Fin (cactusOrder r)), G.Connected ∧ DistinctLengths G ∧ rank G = r ∧
      ∀ s ∈ cycleLengths G, s ≤ r+2 := by
  induction r with
  | zero =>
    let G : SimpleGraph (Fin 1) := ⊥
    have hc : G.Connected := ⟨fun u v => Subsingleton.elim u v ▸ Reachable.refl u⟩
    refine ⟨G,hc,distinctLengths_of_acyclic isAcyclic_bot,?_,?_⟩
    · have ht : G.IsTree := ⟨hc,isAcyclic_bot⟩
      have hcard : edgeCount G + 1 = 1 := by
        simpa only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card, Nat.card_fin] using ht.card_edgeFinset
      change edgeCount G + 1 - 1 = 0
      omega
    · rintro _ ⟨_,p,hp,_⟩
      exact (isAcyclic_bot p hp).elim
  | succ r ih =>
    obtain ⟨G,hg,dg,hr,hlen⟩ := ih
    obtain ⟨u⟩ := hg.nonempty
    let H := cycleGraph (r+3)
    let v : Fin (r+3) := 0
    have hH : H.Connected := cycleGraph_connected
    have hcy := cycleGraph_only_length r
    have sep : Disjoint (cycleLengths G) (cycleLengths H) := by
      apply Set.disjoint_left.mpr
      intro t ha hb
      have := hlen t ha
      rw [show cycleLengths H = _ from hcy.1] at hb
      have : t = r+3 := hb
      omega
    let A := (G ⊕g H) ⊔ edge (.inl u) (.inr v)
    let iso := SimpleGraph.Iso.map finSumFinEquiv A
    obtain ⟨hc,hd⟩ := bridge_assembly (u := u) (v := v) hg hH dg hcy.2 sep
    refine ⟨A.map finSumFinEquiv,iso.connected_iff.mp hc,
      distinctLengths_pullback iso.symm.toHom iso.symm.injective hd,?_,?_⟩
    · have hsum := Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := G) (H := H))
      rw [Fintype.card_sum] at hsum
      have hA := (G ⊕g H).card_edgeFinset_sup_edge (not_adj_sum_inl_inr u v) (by simp)
      have hHcard := cycle_size r
      have ecount : edgeCount G = G.edgeFinset.card := by
        simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
      have mapped : edgeCount (A.map finSumFinEquiv) = A.edgeFinset.card := by
        simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
        exact Nat.card_congr iso.symm.mapEdgeSet
      have cardG := hg.card_vert_le_card_edgeSet_add_one
      simp only [Nat.card_eq_fintype_card,Fintype.card_fin, ← edgeFinset_card] at cardG
      simp only [← edgeFinset_card] at hsum
      change A.edgeFinset.card = _ at hA
      unfold rank at hr ⊢
      change edgeCount (A.map finSumFinEquiv) + 1 - (cactusOrder r + (r+3)) = r+1
      rw [mapped]
      rw [ecount] at hr
      change H.edgeFinset.card = _ at hHcard
      omega
    · intro s hs
      have ha := cycleLengths_pullback iso.symm.toHom iso.symm.injective hs
      change s ∈ cycleLengths ((G ⊕g H) ⊔ edge (.inl u) (.inr v)) at ha
      rw [cycleLengths_bridge (not_reachable_sum_inl_inr u v),cycleLengths_sum] at ha
      rcases ha with ha | ha
      · have := hlen s ha
        omega
      · rw [show cycleLengths H = _ from hcy.1] at ha
        have : s = r+3 := ha
        omega

theorem all_ranks_realizable (r : ℕ) : (realizableOrders r).Nonempty := by
  obtain ⟨G,hg,hd,hr,_⟩ := cactus_witness r
  exact ⟨cactusOrder r,G,hg,hd,hr⟩

end DistinctCycleLengths
