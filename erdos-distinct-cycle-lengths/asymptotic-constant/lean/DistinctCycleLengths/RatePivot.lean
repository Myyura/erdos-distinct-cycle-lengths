module
public import DistinctCycleLengths.MeshCycleSpaceRank
public import DistinctCycleLengths.PackingGeometric
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Independent cycle-length constraints each cost a full geometric atom.
A binary nonsingular minor lifts to an integer nonsingular minor. -/
@[expose] public section
namespace DistinctCycleLengths.PackingGeom
open Finset Matrix Mesh.EarCount
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {d B : ℕ}

theorem binary_pivots (s : Fin d → Finset I)
    (ind : LinearIndependent (ZMod 2) (fun i => chi (s i))) :
    ∃ p : Fin d ↪ I, (Matrix.of (fun i j : Fin d => if p j ∈ s i then 1 else 0) : Matrix (Fin d) (Fin d) ℤ).det ≠ 0 := by
  let A : Matrix (Fin d) I (ZMod 2) := Matrix.of (fun i => chi (s i))
  have rank := LinearIndependent.rank_matrix (M := A) ind
  obtain ⟨K,a,inj,span,indep⟩ := exists_linearIndependent' (ZMod 2) A.col
  let : Finite K := Finite.of_injective a inj
  let : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = d := by
    rw [← finrank_span_eq_card indep,span,← A.rank_eq_finrank_span_cols,rank,Fintype.card_fin]
  let k : Fin d ≃ K := Fintype.equivOfCardEq (by simp [card])
  let p : Fin d ↪ I := k.toEmbedding.trans ⟨a,inj⟩
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of (fun i j => if p j ∈ s i then 1 else 0)
  let h := Int.castRingHom (ZMod 2)
  have lin : LinearIndependent (ZMod 2) (M.map h).col := by
    convert indep.comp k k.injective using 1
    ext i j
    change h (if p i ∈ s j then (1:ℤ) else 0) = chi (s j) (p i)
    by_cases hmem : p i ∈ s j <;> simp [hmem,chi]
  have unit := Matrix.linearIndependent_cols_iff_isUnit.mp lin
  have nz : (M.map h).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  refine ⟨p,?_⟩; change M.det ≠ 0
  intro eq
  apply nz
  change (h.mapMatrix M).det = 0
  rw [← h.map_det,eq,map_zero]

theorem independent_targets (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (s : Fin d → Finset I) (ind : LinearIndependent (ZMod 2) (fun i => chi (s i)))
    (target : Fin d → ℕ) :
    mass (B := B) θ (fun x => ∀ j, cycleLen x (s j) = target j) ≤ θ^d := by
  obtain ⟨p,det⟩ := binary_pivots s ind
  let S := (univ : Finset (Fin d)).map p
  have card : S.card=d := by simp [S]
  conv_rhs => rw [← card]
  apply private_coordinates h0 h1 S
  intro x hx y hy outside
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of (fun i j => if p j ∈ s i then 1 else 0)
  let z (i : I) : ℤ := (len x i:ℤ)-len y i
  have full (i) : ∑ a ∈ s i, z a = 0 := by
    have eq := (hx i).trans (hy i).symm
    unfold cycleLen at eq
    unfold z; rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,eq,sub_self]
  have zero (a : I) (ha : a ∉ S) : z a = 0 := by simp [z,len,outside a ha]
  have ker : A.mulVec (fun j => z (p j)) = 0 := by
    ext i
    change (∑ j, A i j*z (p j)) = 0
    calc
      _ = ∑ a ∈ S, (if a ∈ s i then z a else 0) := by rw [show S = univ.map p from rfl,sum_map]; simp [A,ite_mul]
      _ = ∑ a, (if a ∈ s i then z a else 0) := by
        apply sum_subset (subset_univ S)
        intro a _ ha; simp [zero a ha]
      _ = 0 := by rw [← sum_filter]; simpa using full i
  have z0 : (fun j => z (p j)) = 0 := Matrix.mulVec_injective_of_det_ne_zero (M := A) det
      (by rw [ker,Matrix.mulVec_zero])
  funext a
  by_cases ha : a ∈ S
  · obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    have z' := congrFun z0 j
    change ((len x (p j):ℤ)-len y (p j))=0 at z'
    apply Fin.ext
    unfold len at z'; omega
  · exact outside a ha

end
end DistinctCycleLengths.PackingGeom
