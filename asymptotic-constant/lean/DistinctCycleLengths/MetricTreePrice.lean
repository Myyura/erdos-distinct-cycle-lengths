module

public import DistinctCycleLengths.MetricSubdivision
public import DistinctCycleLengths.TreeUpperBound

/-! # Corollary 5.3 for labelled metric multigraphs

Round edge lengths upwards on a common mesh, ensuring at least three segments
on every edge. The subdivided graph is simple. Its rank is unchanged and its
cycles inject into the original cycles, preserving the rounded lengths.
The error in total length tends to zero with the mesh spacing. -/
public section
namespace DistinctCycleLengths.Mesh.Subdivision
open SimpleGraph Finset TreeBound SpanningTree
open scoped Classical
variable {m n : ℕ}

private theorem uniformLabelPrice (G : Edges m n) (hl : ∀ e, (G e).1 ≠ (G e).2)
    (hi : Function.Injective (edgeLabel G)) (hc : (simpleModel G).Connected) (a : ℝ) (ha : 0 < a) :
    2*(↑(m+1-n) : ℝ) - m*a ≤ ∑ t ∈ cycles G, treePrice (t.card * a) := by
  let H := simpleModel G
  have hcount : edgeCount H = m := by
    have eq : H.edgeFinset = univ.image (edgeLabel G) := by
      ext e
      simp [H,mem_edgeFinset,model_edgeSet G hl,Set.mem_range]
    rw [edgeCount,eq,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have ht := connected_uniform_tree_price cycleTransferLaw H hc a ha
  rw [rank,hcount] at ht
  apply ht.trans
  let toLabels := sourceLabels G
  have images (s) (hs : s ∈ cycleSets H) : (toLabels s).image (edgeLabel G) = s :=
    image_sourceLabels G hl (mem_powerset.mp (mem_filter.mp hs).1)
  have inj : Set.InjOn toLabels (cycleSets H) := by
    intro s hs t ht eq
    rw [← images s hs, ← images t ht, eq]
  have lens (s) (hs : s ∈ cycleSets H) : (toLabels s).card = s.card := by
    rw [← card_image_of_injective _ hi,images s hs]
  calc
    _ = ∑ s ∈ (cycleSets H).image toLabels, treePrice (s.card*a) := by
      rw [sum_image inj]
      exact sum_congr rfl (fun s hs => by rw [lens s hs])
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => treePrice_nonneg _)
      rintro _ hs
      obtain ⟨s,hmem,rfl⟩ := mem_image.mp hs
      exact sourceLabels_cycle G hl hi hmem

theorem subdivision_tree_price (G : Edges m n) (hc : connectedOn G univ univ = true)
    (d : Fin m → ℕ) (hd : ∀ e, 2 ≤ d e) (a : ℝ) (ha : 0 < a) :
    2*(↑(m+1-n) : ℝ) - (∑ e, ((d e+1 : ℕ) : ℝ)*a) ≤
      ∑ t ∈ cycles G, treePrice (∑ e ∈ t, ((d e+1 : ℕ) : ℝ)*a) := by
  obtain ⟨hl,hi⟩ := unitGraph_simple G d hd
  have h := uniformLabelPrice (unitGraph G d) hl hi (unitGraph_connected G d hc) a ha
  have rankEq : Fintype.card (Seg d) + 1 - Fintype.card (Node (Fin n) d) = m+1-n := by
    rw [full_vertex_count,full_edge_count,sum_add_distrib]
    simp; omega
  have num : (Fintype.card (Seg d) : ℝ)*a = ∑ e, ((d e + 1 : ℕ) : ℝ)*a := by
    rw [full_edge_count,Nat.cast_sum,sum_mul]
  rw [rankEq,num] at h
  apply h.trans_eq
  let f (t : ↥(cycles (unitGraph G d))) := treePrice (t.val.card*a)
  calc
    _ = ∑ t, f t := (sum_coe_sort _ _).symm
    _ = ∑ t : ↥(cycles G), f (labelledCycleEquiv G d t) :=
      ((labelledCycleEquiv G d).sum_comp f).symm
    _ = _ := by
      simp only [f,labelledCycle_length,Nat.cast_sum,sum_mul]
      exact sum_coe_sort (cycles G) (fun t => treePrice (∑ e ∈ t, ((d e+1 : ℕ) : ℝ)*a))

/-- The metric cycle price on every connected multigraph with labelled
edges, including loops and parallel pairs, for arbitrary nonnegative real
edge lengths. -/
theorem metric_tree_price (G : Edges m n) (hc : connectedOn G univ univ = true)
    (x : Fin m → ℝ) (hx : ∀ e, 0 ≤ x e) :
    2*(↑(m+1-n) : ℝ) - ∑ e, x e ≤ ∑ t ∈ cycles G, treePrice (∑ e ∈ t, x e) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := ε/(4*((m : ℝ)+1))
  have ha : 0 < a := by dsimp [a]; positivity
  let d (e : Fin m) := ⌈x e / a⌉₊ + 2
  have bounds (e) : x e ≤ ((d e+1 : ℕ) : ℝ)*a ∧ ((d e+1 : ℕ) : ℝ)*a ≤ x e + 4*a := by
    have low := (div_le_iff₀ ha).mp (Nat.le_ceil (x e/a))
    have high := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (hx e) ha.le)).le ha.le
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at high
    dsimp [d]; push_cast
    constructor <;> nlinarith
  have h := subdivision_tree_price G hc d (fun e => by simp [d]) a ha
  have total := sum_le_sum (s := (univ : Finset (Fin m))) (fun e _ => (bounds e).2)
  rw [sum_add_distrib] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have rows : (∑ t ∈ cycles G, treePrice (∑ e ∈ t, ((d e+1 : ℕ) : ℝ)*a)) ≤
      ∑ t ∈ cycles G, treePrice (∑ e ∈ t, x e) :=
    sum_le_sum fun t _ => treePrice_antitone (sum_le_sum fun e _ => (bounds e).1)
  have mul : a * (4*((m : ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [ha.le]

/-- The full price inequality when the finite multigraph is given by its
connected components. -/
theorem metric_tree_price_components {ι : Type*} [Fintype ι] (m n : ι → ℕ)
    (G : ∀ i, Edges (m i) (n i)) (hc : ∀ i, connectedOn (G i) univ univ = true)
    (x : ∀ i, Fin (m i) → ℝ) (hx : ∀ i e, 0 ≤ x i e) :
    2*(∑ i, ((m i+1-n i : ℕ) : ℝ)) - (∑ i, ∑ e, x i e) ≤
      ∑ i, ∑ t ∈ cycles (G i), treePrice (∑ e ∈ t, x i e) := by
  rw [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => metric_tree_price (G i) (hc i) (x i) (hx i)

end DistinctCycleLengths.Mesh.Subdivision
