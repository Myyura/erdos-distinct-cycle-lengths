module
public import DistinctCycleLengths.SeedLabels
public import DistinctCycleLengths.FundamentalCycles
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Dense finite graphs of arbitrarily large girth, by maximality under a
degree cap. The vertices of degree less than six lie in one small ball. -/
@[expose] public section
namespace DistinctCycleLengths.V2.LargeGirth
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ball (G : SimpleGraph V) (u : V) : ℕ → Finset V
  | 0 => {u}
  | k+1 => ball G u k ∪ (G.neighborFinset u).biUnion (fun v => ball G v k)

private theorem walk_mem {G : SimpleGraph V} (k : ℕ) {u v : V} (p : G.Walk u v)
    (len : p.length ≤ k) : v ∈ ball G u k := by
  induction k generalizing u v with
  | zero =>
    cases p with
    | nil => simp [ball]
    | cons _ _ => simp at len
  | succ k ih =>
    cases p with
    | nil =>
      apply mem_union_left
      exact ih (.nil) (Nat.zero_le k)
    | cons adj q =>
      apply mem_union_right
      exact mem_biUnion.mpr ⟨_,(G.mem_neighborFinset _ _).mpr adj,ih q (by simpa using len)⟩

private theorem ball_card {G : SimpleGraph V} (deg : ∀ v, G.degree v ≤ 6) (k : ℕ) (u : V) :
    (ball G u k).card ≤ 7^k := by
  induction k generalizing u with
  | zero => simp [ball]
  | succ k ih =>
    rw [ball]
    have hs := (card_biUnion_le (s := G.neighborFinset u) (t := fun v => ball G v k)).trans
        (sum_le_sum (fun v _ => ih v))
    simp only [sum_const,smul_eq_mul,G.card_neighborFinset_eq_degree] at hs
    have hm := Nat.mul_le_mul_right (7^k) (deg u)
    have hc := card_union_le (ball G u k) ((G.neighborFinset u).biUnion (fun v => ball G v k))
    have one := ih u
    rw [pow_succ]
    omega

/-- Every subgraph on fewer than g edges is acyclic. -/
def ShortFree (G : SimpleGraph V) (g : ℕ) := ∀ H : SimpleGraph V, H ≤ G →
    Nat.card H.edgeSet < g → H.IsAcyclic

private theorem insert_far {G : SimpleGraph V} {g : ℕ} (hG : ShortFree G g) {u v : V}
    (far : ∀ p : G.Walk u v, g ≤ p.length) : ShortFree (G ⊔ edge u v) g := by
  intro H sub size
  rw [Nat.card_eq_fintype_card,← edgeFinset_card] at size
  let J := H ⊓ G
  have small : J.edgeFinset.card < g := (card_le_card (edgeFinset_mono (inf_le_left (b := G)))).trans_lt size
  have miss : ¬J.Reachable u v := by
    rintro ⟨q⟩
    let p := q.toPath
    have plen := p.property.isTrail.length_le_card_edgeFinset
    have lower := far (p.val.mapLe (show J ≤ G from inf_le_right))
    simp only [Walk.length_mapLe] at lower
    omega
  have smJ : Nat.card J.edgeSet < g := by simpa only [edgeFinset_card,← Nat.card_eq_fintype_card] using small
  have ac := (hG J inf_le_right smJ).sup_edge_of_not_reachable miss
  apply ac.anti
  intro a b h
  rcases sub h with hg|he
  · exact Or.inl ⟨h,hg⟩
  · exact Or.inr he

private theorem neigh_edge {u v w : V} :
    (edge u v).neighborFinset w ⊆ (if w=u then {v} else if w=v then {u} else ∅) := by
  intro t ht
  have a := (edge_adj u v w t).mp (((edge u v).mem_neighborFinset w t).mp ht)
  grind

private theorem insert_degree {G : SimpleGraph V} {u v : V} (base : ∀ w, G.degree w ≤ 6)
    (du : G.degree u < 6) (dv : G.degree v < 6) (w : V) : (G ⊔ edge u v).degree w ≤ 6 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup]
  have h := (card_union_le (G.neighborFinset w) ((edge u v).neighborFinset w)).trans
    (Nat.add_le_add_left (card_le_card (neigh_edge (u := u) (v := v) (w := w))) _)
  rw [card_neighborFinset_eq_degree] at h
  split_ifs at h with h₁ h₂
  · subst w; simp at h; omega
  · subst w; simp at h; omega
  · simpa using h.trans (by simpa using base w)

private theorem sparse_dense (g : ℕ) (hg : 2 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ 2*n ≤ G.edgeFinset.card ∧ ShortFree G g := by
  let n := 3*7^g+1
  let A := (univ : Finset (SimpleGraph (Fin n))).filter
    (fun G => ShortFree G g ∧ ∀ v, G.degree v ≤ 6)
  have ane : A.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,?_,by simp⟩⟩
    intro H sub _
    exact isAcyclic_bot.anti sub
  obtain ⟨G,mem,best⟩ := exists_max_image A (fun H => H.edgeFinset.card) ane
  obtain ⟨free,deg⟩ := (mem_filter.mp mem).2
  let low := univ.filter (fun v => G.degree v < 6)
  have cluster : low.card ≤ 7^g := by
    by_cases hl : low.Nonempty
    · obtain ⟨u,hu⟩ := hl
      apply (card_le_card (t := ball G u g) ?_).trans (ball_card deg g u)
      intro v hv
      by_contra out
      have far (p : G.Walk u v) : g ≤ p.length := by
        by_contra! short
        exact out (walk_mem g p short.le)
      have ne : u ≠ v := by rintro rfl; have := far (.nil); simp at this; omega
      have na : ¬ G.Adj u v := by
        intro adj
        have := far adj.toWalk
        simp at this
        omega
      have add : G ⊔ edge u v ∈ A := mem_filter.mpr ⟨mem_univ _,insert_far free far,
        fun w => by simpa only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using
          insert_degree deg (mem_filter.mp hu).2 (mem_filter.mp hv).2 w⟩
      have bound := best _ add
      have more := card_edgeFinset_sup_edge (G := G) na ne
      simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at bound more
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hl]
  have lower : 6*(n-low.card) ≤ ∑ v, G.degree v := by
    calc
      6*(n-low.card) = ∑ _v ∈ univ \ low, (6:ℕ) := by
        rw [sum_const,smul_eq_mul,card_sdiff,inter_univ,card_univ,Fintype.card_fin,mul_comm]
      _ ≤ ∑ v ∈ univ \ low, G.degree v := sum_le_sum fun v hv => by
        have notlow := (mem_sdiff.mp hv).2
        simpa [low] using notlow
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun v => Nat.zero_le (G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at lower
  refine ⟨n,G,by dsimp [n]; omega,?_,free⟩
  dsimp only [n] at lower ⊢
  omega

private theorem dense_connected (g : ℕ) (hg : 2 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ 2*n ≤ G.edgeFinset.card ∧ ShortFree G g := by
  obtain ⟨n,G,pos,dense,free⟩ := sparse_dense g hg
  let A := (univ : Finset (SimpleGraph (Fin n))).filter (fun H => G ≤ H ∧ ShortFree H g)
  obtain ⟨H,mem,best⟩ := exists_max_image A (fun H => H.edgeFinset.card)
    (show A.Nonempty from ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,free⟩⟩)
  obtain ⟨incl,fH⟩ := (mem_filter.mp mem).2
  let := Fin.pos_iff_nonempty.mp pos
  refine ⟨n,H,⟨?_⟩,dense.trans (card_le_card (edgeFinset_mono incl)),fH⟩
  intro u v
  by_contra apart
  have ne : u ≠ v := fun eq => apart (eq ▸ Reachable.rfl)
  have add : H ⊔ edge u v ∈ A := mem_filter.mpr ⟨mem_univ _,incl.trans le_sup_left,
    insert_far fH (fun p => (apart p.reachable).elim)⟩
  have bound := best _ add
  have more := card_edgeFinset_sup_edge (G := H) (fun adj => apart adj.reachable) ne
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at bound more
  omega

open Mesh Mesh.Subdivision in
/-- A connected labelled seed for the tail row at every block-rank cutoff. -/
theorem tail_seed (B : ℕ) (hB : 1 ≤ B) :
    ∃ (m n : ℕ) (G : Edges m n), connectedOn G univ univ = true ∧
      0 < m+1-n ∧ m ≤ 2*(m+1-n) ∧ ∀ C ∈ cycles G, 8*B < C.card := by
  obtain ⟨n,H,hc,hm,hg⟩ := dense_connected (8*B+1) (by omega)
  have count : edgeCount H = H.edgeFinset.card := by
    simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
  refine ⟨edgeCount H,n,labelsOf H, labels_connected hc,by omega,by omega,?_⟩
  intro C hC
  let S := C.image (edgeLabel (labelsOf H))
  have cyc : S ∈ cycleSets H := by
    rw [← labels_model H]
    exact image_cycle_walk (labelsOf H) (labels_simple H).1 (labels_simple H).2 hC
  have sub := mem_powerset.mp (mem_filter.mp cyc).1
  have hs : S.card = C.card := card_image_of_injective _ (labels_simple H).2
  by_contra! short
  have small : Nat.card (SpanningTree.graphOf S).edgeSet < 8*B+1 := by
    rw [Nat.card_eq_fintype_card,← edgeFinset_card,SpanningTree.edges_graphOf H sub,hs]
    omega
  have ac := hg _ (SpanningTree.graphOf_le H sub) small
  obtain ⟨_,p,hp,_⟩ := (mem_cycleSets _).mp ((SpanningTree.cycleSurvives H sub).mpr ⟨cyc,Subset.rfl⟩)
  exact ac p hp

end
end DistinctCycleLengths.V2.LargeGirth
