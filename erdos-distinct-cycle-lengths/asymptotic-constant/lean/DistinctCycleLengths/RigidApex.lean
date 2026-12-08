module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Push

/-! # Deleting an apex from a simple 3-connected skeleton

Vertex connectivity is expressed by cuts on the surviving vertices after deletion.
The rank is the connected Euler rank, written in the integers.
-/

@[expose] public section

namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph

variable {V : Type*} [Fintype V]

/-- After removing fewer than `k` vertices, no cut separates two survivors. -/
def VertexConnectivity (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ (r : Finset V), r.card < k → ∀ c : V → Bool,
    (∀ x ∉ r, ∀ y ∉ r, G.Adj x y → c x = c y) →
    ∀ x ∉ r, ∀ y ∉ r, c x = c y

variable (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

abbrev Off (v : V) := ({v}ᶜ : Set V)

private theorem card_off (v : V) : Fintype.card (Off v) + 1 = Fintype.card V := by
  have h := Fintype.card_subtype_compl (· = v)
  have : Nonempty V := ⟨v⟩
  have hV := Fintype.card_pos (α := V)
  have hv : Fintype.card {x : V // x = v} = 1 := by
    let : Unique {x : V // x = v} := ⟨⟨⟨v, rfl⟩⟩, fun x => Subtype.ext x.property⟩
    exact Fintype.card_unique
  change Fintype.card {x : V // ¬x = v} + 1 = _
  rw [h, hv]
  omega

omit [DecidableRel G.Adj] in
theorem vertexConnectivity_delete {k : ℕ} (h : VertexConnectivity G (k+1)) (v : V) :
    VertexConnectivity (G.induce (Off v)) k := by
  classical
  have hcard := card_off v
  refine ⟨by have := h.1; omega, ?_⟩
  intro r hr c hc x hx y hy
  let f : Off v ↪ V := Function.Embedding.subtype _
  let R := insert v (r.map f)
  have hR : R.card < k+1 := by
    have hb := Finset.card_insert_le v (r.map f)
    simp only [Finset.card_map] at hb
    dsimp [R]
    omega
  let C (z : V) : Bool := if hz : z ≠ v then c ⟨z,hz⟩ else false
  have hkeep (z : Off v) : z.val ∉ R ↔ z ∉ r := by
    have hz : z.val ≠ v := z.property
    simp [R, f, hz]
  have hedge : ∀ z ∉ R, ∀ w ∉ R, G.Adj z w → C z = C w := by
    intro z hz w hw hzw
    have hzv : z ≠ v := fun h => hz (h ▸ mem_insert_self ..)
    have hwv : w ≠ v := fun h => hw (h ▸ mem_insert_self ..)
    simpa [C, hzv, hwv] using hc ⟨z,hzv⟩ ((hkeep _).mp hz)
      ⟨w,hwv⟩ ((hkeep _).mp hw) hzw
  have hxy := h.2 R hR C hedge x ((hkeep x).mpr hx) y ((hkeep y).mpr hy)
  simpa [C, show x.val ≠ v from x.property, show y.val ≠ v from y.property] using hxy

theorem degree_lower {k : ℕ} (h : VertexConnectivity G k) (x : V) : k ≤ G.degree x := by
  classical
  by_contra! hsmall
  let r := G.neighborFinset x
  have hr : r.card < k := by simpa [r] using hsmall
  have hx : x ∉ r := by simp [r]
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := insert x r)
    (t := univ) (by rw [Finset.card_insert_of_notMem hx, Finset.card_univ]; have := h.1; omega)
  have hne : w ≠ x := fun h => hw (h ▸ mem_insert_self ..)
  have hwr : w ∉ r := fun hw' => hw (Finset.mem_insert_of_mem hw')
  let c (z : V) := decide (z=x)
  have hedge : ∀ z ∉ r, ∀ t ∉ r, G.Adj z t → c z = c t := by
    intro z hz t ht ezt
    have hzx : z ≠ x := by rintro rfl; exact ht ((G.mem_neighborFinset _ _).mpr ezt)
    have htx : t ≠ x := by rintro rfl; exact hz ((G.mem_neighborFinset _ _).mpr ezt.symm)
    simp [c,hzx,htx]
  have := h.2 r hr c hedge x hx w hwr
  simp [c,hne] at this

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected {k : ℕ} (hk : 0 < k) (h : VertexConnectivity G k) : G.Connected := by
  classical
  have hV := h.1
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  intro x y
  let c (z : V) := decide (G.Reachable x z)
  have hedge : ∀ u ∉ (∅ : Finset V), ∀ w ∉ (∅ : Finset V), G.Adj u w → c u = c w := by
    intro u _ w _ e
    have eq : G.Reachable x u ↔ G.Reachable x w :=
      ⟨fun p => p.trans e.reachable, fun p => p.trans e.symm.reachable⟩
    simp only [c, eq]
  have hxy := h.2 ∅ (by simpa using hk) c hedge x (by simp) y (by simp)
  simpa [c] using hxy

/-- The Euler rank for a connected graph. -/
noncomputable def rank : ℤ := (G.edgeFinset.card : ℤ) - Fintype.card V + 1

theorem rank_delete (v : V) : rank (G.induce (Off v)) = rank G - G.degree v + 1 := by
  have hdeg : G.degree v ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  have hv := card_off v
  have he := (G.card_edgeFinset_induce_compl_singleton v).trans (G.card_edgeFinset_deleteIncidenceSet v)
  unfold rank
  change ((G.induce (Off v)).edgeFinset.card : ℤ) - _ + 1 = _
  change (G.induce (Off v)).edgeFinset.card = _ at he
  omega

theorem degree_upper (h : VertexConnectivity G 2) (x : V) :
    (G.degree x : ℤ) ≤ 2 * rank G := by
  classical
  have hb : (∑ _v ∈ (Finset.univ : Finset V).erase x, 2) ≤
      ∑ v ∈ (Finset.univ : Finset V).erase x, G.degree v :=
    Finset.sum_le_sum (fun v _ => degree_lower G h v)
  have hsum := Finset.sum_erase_add (s := Finset.univ) (fun v => G.degree v) (a := x) (mem_univ x)
  have hcard := Finset.card_erase_of_mem (s := (Finset.univ : Finset V)) (mem_univ x)
  have : Nonempty V := ⟨x⟩
  have hv := Fintype.card_pos (α := V)
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [sum_const, smul_eq_mul, Finset.card_univ] at hb hcard
  unfold rank
  omega

theorem tree_omissions {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hle : T ≤ G) :
    (((G.edgeFinset \ T.edgeFinset).card : ℕ) : ℤ) = rank G := by
  have hsub : T.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hle
  rw [Finset.card_sdiff_of_subset hsub]
  have hc := hT.card_edgeFinset
  have hm := Finset.card_le_card hsub
  unfold rank
  omega

/-- The rigid apex conclusions about the unexpanded simple skeleton, for every vertex. -/
theorem rigid_apex_skeleton (h : VertexConnectivity G 3) (v : V) :
    let Y := G.induce (Off v)
    let a := rank G - G.degree v + 1
    VertexConnectivity Y 2 ∧ rank Y = a ∧
      (∀ y, (Y.degree y : ℤ) ≤ 2*a) ∧ (∃ T ≤ Y, T.IsTree) ∧
      ∀ (T : SimpleGraph (Off v)) [DecidableRel T.Adj], T.IsTree → T ≤ Y →
        (((Y.edgeFinset \ T.edgeFinset).card : ℕ) : ℤ) = a := by
  dsimp only
  have hY := vertexConnectivity_delete (k := 2) G h v
  have ha := rank_delete G v
  refine ⟨hY, ha, fun y => (degree_upper _ hY y).trans_eq (congrArg (2*·) ha),
    (connected _ (by decide : 0<2) hY).exists_isTree_le, ?_⟩
  intro T _ ht hle
  exact (tree_omissions _ ht hle).trans ha

end DistinctCycleLengths.RigidApex
