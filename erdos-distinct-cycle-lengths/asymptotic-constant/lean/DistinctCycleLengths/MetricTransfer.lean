module

public import DistinctCycleLengths.MetricTreeMatrix
public import DistinctCycleLengths.MetricTreeMarginals
public import DistinctCycleLengths.PolynomialFactors

/-! The cycle restriction of the transfer-current law for arbitrary real
conductances, on the labelled edges of a finite connected multigraph. -/
@[expose] public section
namespace DistinctCycleLengths.MetricTrees
open SimpleGraph Finset Matrix Mesh Mesh.Subdivision TreeBound
open scoped Classical Matrix
noncomputable section
variable {m n : ℕ} (G : Edges m n) (x : Fin m → ℝ)

private theorem laplacian_psd (root : Fin n) (u : Fin m → ℝ) (hu : ∀ e, 0 ≤ u e) :
    (laplacian G root u).PosSemidef := by
  simpa only [laplacian,conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hu).mul_mul_conjTranspose_same (inc G root)

private theorem laplacian_add_smul (root : Fin n) (u v : Fin m → ℝ) (z : ℝ) :
    laplacian G root (u+z•v) = laplacian G root u + z • laplacian G root v := by
  simp only [laplacian,show diagonal (u+z•v) = diagonal u + diagonal (z•v) from (diagonal_add u (z•v)).symm,diagonal_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem weighted_cycle_factors (hc : spans G univ) (hx : ∀ e, 0 < x e) {c} (hcy : c ∈ cycles G) :
    ∃ w : Fin (c.card-1) → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j : ℕ,
      (∑ T ∈ trees G, weight x T * ((c ∩ T).card.choose j : ℝ)) =
        Z G x * ∑ S ∈ (univ : Finset (Fin (c.card-1))).powersetCard j, ∏ i ∈ S, w i := by
  obtain ⟨root,-⟩ := hc.1
  let u (e : Fin m) := (x e)⁻¹
  let v (e : Fin m) := if e ∈ c then u e else 0
  let A := laplacian G root u
  let B := laplacian G root v
  have hu (e) : 0 ≤ u e := (inv_pos.mpr (hx e)).le
  have hdet : A.det = Z G x := weighted_matrix_tree G root u
  have pos := Z_pos G x hc hx
  have hA : A.PosDef := (laplacian_psd G root _ hu).posDef_iff_det_ne_zero.mpr (hdet ▸ pos.ne')
  have hB : B.PosSemidef := laplacian_psd G root _ fun e => by dsimp [v]; split_ifs <;> simp [hu]
  have minus : A-B = laplacian G root (u + (-1:ℝ) • v) := by
    rw [laplacian_add_smul,neg_one_smul,sub_eq_add_neg]
  have hAB : (A-B).PosSemidef := by
    rw [minus]; apply laplacian_psd
    intro e; dsimp [v]; split_ifs <;> simp [hu]
  obtain ⟨w,hw,hpg⟩ := SpanningTree.determinantPencil A B hA hB hAB
  refine SpanningTree.weightedCompressedCoefficients (trees G) (fun t => (c ∩ t).card)
    (c.card-1) ?_ (weight x) (Z G x) pos w hw ?_
  · intro t ht
    obtain ⟨e,he,hn⟩ := not_subset.mp (no_tree_cycle G ht hcy)
    have hmissing := card_pos.mpr (show (c \ t).Nonempty from ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩)
    have htotal := card_inter_add_card_sdiff c t
    omega
  · intro z
    have pg := hpg z
    rw [hdet,← laplacian_add_smul G root u v z,weighted_matrix_tree] at pg
    rw [← pg]
    apply sum_congr rfl
    intro T _
    have entry (e) : (u+z•v) e = u e * (if e ∈ c then 1+z else 1) := by
      dsimp [v]; split_ifs <;> ring
    simp_rw [entry]
    rw [prod_mul_distrib,prod_ite_mem,prod_const,inter_comm]
    rfl

theorem total_rho (hc : spans G univ) (hx : ∀ e, 0 < x e) {c} (hcy : c ∈ cycles G) :
    1 ≤ ∑ e ∈ c, rho G x e := by
  have hz := Z_pos G x hc hx
  simp only [rho,← sum_div,mass_if]
  apply (le_div_iff₀ hz).mpr
  rw [one_mul,sum_comm]
  apply sum_le_sum
  intro T ht
  obtain ⟨e,he,en⟩ := not_subset.mp (no_tree_cycle G ht hcy)
  have h := single_le_sum (s := c) (f := fun f => if f ∉ T then weight x T else 0)
    (fun f _ => by split_ifs <;> simp [(weight_pos x hx T).le]) he
  simpa [en] using h

theorem cycle_trace_and_top (hc : spans G univ) (hx : ∀ e, 0 < x e) {c} (hcy : c ∈ cycles G) :
    ∃ w : Fin (c.card-1) → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, w i) = (c.card : ℝ) - ∑ e ∈ c, rho G x e ∧
      probability G x c = ∏ i, w i := by
  obtain ⟨w,hw,coeff⟩ := weighted_cycle_factors G x hc hx hcy
  refine ⟨w,hw,?_,?_⟩
  · have one := coeff 1
    simp only [Nat.choose_one_right,powersetCard_one,sum_map,Function.Embedding.coeFn_mk,prod_singleton] at one
    have missing (T : Finset (Fin m)) : (∑ e ∈ c, if e ∉ T then weight x T else 0) =
        weight x T * ((c \ T).card : ℝ) := by
      rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,nsmul_eq_mul,mul_comm]
    have sumMissing : (∑ e ∈ c, mass G x (e ∉ ·)) = ∑ T ∈ trees G, weight x T * ((c \ T).card : ℝ) := by
      simp only [mass_if]
      rw [sum_comm]
      apply sum_congr rfl; intro T _; exact missing T
    have total : (∑ T ∈ trees G, weight x T*(c ∩ T).card) + (∑ e ∈ c, mass G x (e ∉ ·)) =
        Z G x * (c.card : ℝ) := by
      rw [sumMissing,← sum_add_distrib,Z,sum_mul]
      apply sum_congr rfl; intro T _
      rw [← mul_add,← Nat.cast_add,card_inter_add_card_sdiff]
    rw [one] at total
    simp only [rho,← sum_div]
    apply (mul_right_cancel₀ (Z_pos G x hc hx).ne')
    rw [sub_mul,div_mul_cancel₀ _ (Z_pos G x hc hx).ne']
    linarith
  · have top := coeff (c.card-1)
    have single : (univ : Finset (Fin (c.card-1))).powersetCard (c.card-1) = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin (c.card-1)))
    rw [single,sum_singleton] at top
    unfold probability
    apply (div_eq_iff (Z_pos G x hc hx).ne').mpr
    rw [mul_comm,← top,mass_if]
    apply sum_congr rfl
    intro T ht
    have tot := card_inter_add_card_sdiff c T
    obtain ⟨e,he,hn⟩ := not_subset.mp (no_tree_cycle G ht hcy)
    have non := card_pos.mpr (show (c \ T).Nonempty from ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩)
    split_ifs with one
    · rw [show (c ∩ T).card = c.card-1 by omega,Nat.choose_self,Nat.cast_one,mul_one]
    · rw [Nat.choose_eq_zero_of_lt (by omega : (c ∩ T).card < c.card-1),Nat.cast_zero,mul_zero]

theorem cycle_probability_bound (hc : spans G univ) (hx : ∀ e, 0 < x e) {c} (hcy : c ∈ cycles G)
    (hk : 2 ≤ c.card) :
    let s := ∑ e ∈ c, rho G x e
    let avg := ((c.card : ℝ)-s)/((c.card : ℝ)-1)
    probability G x c ≤ avg^(c.card-1) ∧ avg^(c.card-1) ≤ Real.exp (1-s) := by
  obtain ⟨w,hw,hs,hp⟩ := cycle_trace_and_top G x hc hx hcy
  have pos : (univ : Finset (Fin (c.card-1))).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have sz : ((univ : Finset (Fin (c.card-1))).card : ℝ) = (c.card : ℝ)-1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ c.card)]
  rw [hp]
  have mean := spectralMeanBound univ pos w (fun i _ => (hw i).1) (s := ∑ e ∈ c, rho G x e)
    (by rw [sz]; linarith)
  simpa only [card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ c.card),Nat.cast_one,sub_add_cancel] using mean

theorem loop_probability (hc : spans G univ) (hx : ∀ e, 0 < x e) {c} (hcy : c ∈ cycles G)
    (hk : c.card = 1) :
    (∑ e ∈ c, rho G x e) = 1 ∧ probability G x c = 1 := by
  obtain ⟨w,_,hs,hp⟩ := cycle_trace_and_top G x hc hx hcy
  obtain ⟨e,he⟩ := card_eq_one.mp hk
  subst c
  simp at hs hp ⊢
  exact ⟨by linarith,hp⟩

/-- Lemma 5.2 for the normalized measure with mass proportional to the product
of reciprocal edge lengths. Cycles are the connected 2-regular labelled edge
sets of the multigraph. -/
theorem weighted_tree (hc : connectedOn G univ univ = true) (hx : ∀ e, 0 < x e) :
    let len (c : Finset (Fin m)) := ∑ e ∈ c, x e
    let s (c : Finset (Fin m)) := ∑ e ∈ c, rho G x e
    (∑ c ∈ cycles G, probability G x c) = (m+1-n : ℕ) ∧
    (∀ e, rho G x e = ∑ c ∈ cycles G, if e ∈ c then probability G x c * x e / len c else 0) ∧
    (∑ c ∈ cycles G, probability G x c * (len c / s c)) ≤ ∑ e, x e ∧
    ∀ c ∈ cycles G, 1 ≤ s c ∧
      (2 ≤ c.card →
        probability G x c ≤ (((c.card : ℝ)-s c)/((c.card : ℝ)-1))^(c.card-1) ∧
        (((c.card : ℝ)-s c)/((c.card : ℝ)-1))^(c.card-1) ≤ Real.exp (1-s c)) ∧
      (c.card = 1 → s c = 1 ∧ probability G x c = 1) := by
  have conn : spans G univ := by simpa [spans] using (cut_iff_vertex G univ).mp hc
  exact ⟨rank_sum G x conn hx,fun e => (edge_marginal G x hx e).symm,tree_cost G x conn hx,
    fun c hcy => ⟨total_rho G x conn hx hcy,cycle_probability_bound G x conn hx hcy,
      loop_probability G x conn hx hcy⟩⟩

end
end DistinctCycleLengths.MetricTrees
