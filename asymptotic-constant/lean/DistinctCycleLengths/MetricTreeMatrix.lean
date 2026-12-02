module

public import DistinctCycleLengths.MetricSpanningTrees
public import DistinctCycleLengths.WeightedKirchhoff
public import DistinctCycleLengths.MatrixPencil

/-! Matrix-tree and cycle-marking identities for graphs with labelled
parallel edges. Repeated incidence columns give vanishing minors. A loop
is a zero column. All other maximal minors are the ordinary tree minors
of the underlying simple graph, up to a permutation of columns. -/
@[expose] public section
namespace DistinctCycleLengths.MetricTrees
open SimpleGraph Finset Matrix Mesh Mesh.Subdivision
open scoped Classical Matrix
noncomputable section
variable {m n : ℕ} (G : Edges m n) (root : Fin n)

abbrev Rows {n : ℕ} (root : Fin n) := {v : Fin n // v ≠ root}

def inc : Matrix (Rows root) (Fin m) ℝ :=
  ((simpleModel G).reducedIncMatrix ℝ root).submatrix id (edgeLabel G)

def laplacian (u : Fin m → ℝ) : Matrix (Rows root) (Rows root) ℝ :=
  (inc G root * diagonal u) * (inc G root)ᵀ

private theorem tree_edges {T : Finset (Fin m)} (ht : T ∈ trees G) :
    (skeleton G T).edgeFinset = T.image (edgeLabel G) ∧ Set.InjOn (edgeLabel G) T := by
  obtain ⟨conn,tr⟩ := (mem_trees G).mp ht
  have lb := ((spans_iff G T).mp conn).card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,← SimpleGraph.edgeFinset_card] at lb
  have sub := skeleton_edges_subset G T
  have subcard := card_le_card sub
  have img := card_image_le (s := T) (f := edgeLabel G)
  exact ⟨eq_of_subset_of_card_le sub (by omega),card_image_iff.mp (by omega)⟩

private theorem tree_size {T} (ht : T ∈ trees G) : T.card = Fintype.card (Rows root) := by
  have h := SimpleGraph.card_ne_root_add_one root
  simp only [Fintype.card_fin] at h
  exact Nat.add_right_cancel (((mem_trees G).mp ht).2.trans h.symm)

theorem labelled_minor (T : Finset (Fin m)) (hs : T.card = Fintype.card (Rows root)) :
    ((inc G root).submatrix (Fintype.equivFin (Rows root)).symm (T.orderEmbOfFin hs)).det^2 =
      if T ∈ trees G then 1 else 0 := by
  let R := Rows root
  let I := Fin (Fintype.card R)
  let U := T.image (edgeLabel G)
  let H := simpleModel G
  let N := H.reducedIncMatrix ℝ root
  let row := (Fintype.equivFin R).symm
  let src := T.orderIsoOfFin hs
  let A := (inc G root).submatrix row (T.orderEmbOfFin hs)
  change A.det ^ 2 = _
  by_cases hi : Set.InjOn (edgeLabel G) T
  · have hu : U.card = Fintype.card R := (card_image_of_injOn hi).trans hs
    let dst := U.orderIsoOfFin hu
    let f (t : T) : U := ⟨edgeLabel G t.val,mem_image_of_mem _ t.property⟩
    let lift : T ≃ U := Equiv.ofBijective f ⟨fun a b eq => Subtype.ext (hi a.property b.property
      (congrArg Subtype.val eq)), fun z => by
        obtain ⟨e,he,eq⟩ := mem_image.mp z.property
        exact ⟨⟨e,he⟩,Subtype.ext eq⟩⟩
    let perm : I ≃ I := src.toEquiv.trans (lift.trans dst.toEquiv.symm)
    let B := N.submatrix row (U.orderEmbOfFin hu)
    have same (j : I) : (dst (perm j)).val = edgeLabel G (src j).val := by
      change (dst.toEquiv (dst.toEquiv.symm (lift (src j)))).val = _
      rw [Equiv.apply_symm_apply]; rfl
    have ab : A = B.submatrix (Equiv.refl I) perm := by
      ext i j
      change N (row i) (edgeLabel G (src j).val) = N (row i) (dst (perm j)).val
      rw [same]
    have square : A.det^2 = B.det^2 := by
      rw [← sq_abs A.det,← sq_abs B.det,ab,Matrix.abs_det_submatrix_equiv_equiv]
    have minor := SimpleGraph.sq_det_minor_eq_ite ℝ H root U hu
    rw [square]
    change B.det^2 = _ at minor
    rw [minor]
    congr 1
    apply propext
    constructor
    · rintro ⟨_,hc⟩
      apply (mem_trees G).mpr
      have h := SimpleGraph.card_ne_root_add_one root
      simp only [Fintype.card_fin] at h
      exact ⟨(spans_iff G T).mpr hc,(congrArg (·+1) hs).trans h⟩
    · intro ht
      have edge := (tree_edges G ht).1
      refine ⟨?_,(spans_iff G T).mp ((mem_trees G).mp ht).1⟩
      intro z hz
      obtain ⟨e,_,rfl⟩ := mem_image.mp hz
      change edgeLabel G e ∈ (simpleModel G).edgeSet
      rw [simpleModel,edgeSet_fromEdgeSet]
      refine ⟨⟨e,rfl⟩,?_⟩
      have mem : edgeLabel G e ∈ (skeleton G T).edgeFinset := by rw [edge]; exact hz
      exact (skeleton G T).not_isDiag_of_mem_edgeFinset mem
  · have nt : T ∉ trees G := fun ht => hi (tree_edges G ht).2
    rw [ite_eq_right nt]
    suffices zero : A.det = 0 by simp [zero]
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨a,ha,b,hb,hab,ne⟩ := hi
    let i := src.symm ⟨a,ha⟩
    let j := src.symm ⟨b,hb⟩
    have ii : (src i).val = a := by simp [i]
    have jj : (src j).val = b := by simp [j]
    apply Matrix.det_zero_of_column_eq (show i ≠ j from fun eq => ne (ii.symm.trans ((congrArg (fun k => (src k).val) eq).trans jj)))
    intro k
    change N (row k) (edgeLabel G (src i).val) = N (row k) (edgeLabel G (src j).val)
    rw [ii,jj,hab]

theorem weighted_matrix_tree (u : Fin m → ℝ) :
    (laplacian G root u).det = ∑ T ∈ trees G, ∏ e ∈ T, u e := by
  let R := Rows root
  let N := inc G root
  let Size := {S : Finset (Fin m) // S.card = Fintype.card R}
  let rows := (Fintype.equivFin R).symm
  let cols (S : Size) := S.val.orderEmbOfFin S.2
  have term (S : Size) : ((N * diagonal u).submatrix rows (cols S)).det *
      (Nᵀ.submatrix (cols S) rows).det = if S.val ∈ trees G then ∏ e ∈ S.val, u e else 0 := by
    let A := N.submatrix rows (cols S)
    have scale : (N * diagonal u).submatrix rows (cols S) =
        Matrix.of (fun i j => u (cols S j) * A i j) := by
      ext i j; simp [A,mul_comm]
    have ht : Nᵀ.submatrix (cols S) rows = Aᵀ := rfl
    have prodCols : (∏ i, u (cols S i)) = ∏ e ∈ S.val, u e :=
      ((S.val.orderIsoOfFin S.property).toEquiv.prod_comp (fun e : S.val => u e.val)).trans
        (Finset.prod_coe_sort S.val u)
    rw [scale,Matrix.det_mul_row,prodCols,ht,Matrix.det_transpose,mul_assoc,← sq]
    have h := labelled_minor G root S.val S.property
    change A.det^2 = _ at h
    rw [h]; split_ifs <;> simp
  unfold laplacian
  rw [Matrix.det_mul_cauchyBinet]
  change (∑ S : Size, ((N * diagonal u).submatrix rows (cols S)).det *
    (Nᵀ.submatrix (cols S) rows).det) = _
  simp_rw [term]
  rw [← sum_filter]
  apply sum_bij (fun S _ => S.val)
  · intro S hS; exact (mem_filter.mp hS).2
  · intro S _ D _ h; exact Subtype.ext h
  · intro T hT
    exact ⟨⟨T,tree_size G root hT⟩,mem_filter.mpr ⟨mem_univ _,hT⟩,rfl⟩
  · intro _ _; rfl

end
end DistinctCycleLengths.MetricTrees
