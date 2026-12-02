module

public import DistinctCycleLengths.MeshRoundedGraph
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms

/-! Binary rank of every family of cycle vectors survives forest
contraction and subdivision. Rank here is the module dimension of their
span over the two-element field. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision
open scoped BigOperators Classical
noncomputable section

variable {I E D : Type*} [DecidableEq E] [DecidableEq D]

def binaryRank (c : I → Finset E) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun i => chi (c i))))

private def lc (c : I → Finset E) := Finsupp.linearCombination (ZMod 2) (fun i => chi (c i))

private theorem value_lc (c : I → Finset E) (l : I →₀ ZMod 2) (e : E) :
    lc c l e = ∑ i ∈ l.support, l i * chi (c i) e := by
  simp [lc,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]

private theorem calcRank (v : I → Finset E) :
    binaryRank v = Module.finrank (ZMod 2) ((I →₀ ZMod 2) ⧸ LinearMap.ker (lc v)) := by
  rw [(lc v).quotKerEquivRange.finrank_eq]
  rw [binaryRank,lc,Finsupp.range_linearCombination]

private theorem rank_of_relations (c : I → Finset E) (d : I → Finset D)
    (eq : ∀ l, lc c l = 0 ↔ lc d l = 0) : binaryRank c = binaryRank d := by
  have ker : LinearMap.ker (lc c) = LinearMap.ker (lc d) := Submodule.ext fun l => eq l
  rw [calcRank c,calcRank d,ker]

theorem embedding_rank (c : I → Finset E) (e : E ↪ D) :
    binaryRank (fun i => (c i).map e) = binaryRank c := by
  apply rank_of_relations
  intro l
  have coord (a : E) : lc (fun i => (c i).map e) l (e a) = lc c l a := by simp [value_lc,chi]
  constructor
  · intro z
    ext a
    simpa [z] using (coord a).symm
  · intro z
    ext a
    by_cases h : ∃ b, e b = a
    · obtain ⟨b,rfl⟩ := h; simp [coord,z]
    · have miss (i : I) : a ∉ (c i).map e := fun ha =>
        let ⟨b,_,eq⟩ := mem_map.mp ha; h ⟨b,eq⟩
      simp [value_lc,chi,miss]

theorem subdivision_rank (c : I → Finset E) (d : E → ℕ) :
    binaryRank (fun i => lift d (c i)) = binaryRank c := by
  apply rank_of_relations
  intro l
  have eq (a : Seg d) : lc (fun i => lift d (c i)) l a = lc c l a.1 := by simp [value_lc,chi]
  constructor
  · intro z; ext a; simpa [z] using (eq ⟨a,0⟩).symm
  · intro z; ext a; simp [eq,z]

variable {m n : ℕ} {G : Edges m n}

theorem forest_contraction_rank {F : Finset (Fin m)} (ind : Independent G F)
    (c : I → Finset (Fin m)) (hc : ∀ i, QuotientEven G F (c i)) :
    binaryRank (fun i => forestLift G F (c i)) = binaryRank c := by
  apply rank_of_relations
  intro l
  let C := fun i => forestLift G F (c i)
  have info (i : I) := forestLift_spec (hc i)
  have outside (e) (he : e ∉ F) : lc C l e = lc c l e := by
    rw [value_lc,value_lc]
    apply sum_congr rfl
    intro i _
    have eq := show e ∈ C i \ F ↔ e ∈ c i by rw [(info i).1]
    simp only [mem_sdiff,he,not_false_eq_true,and_true] at eq
    simp [chi,eq]
  constructor
  · intro hz; ext e
    by_cases he : e ∈ F
    · have miss (i) : e ∉ c i := fun h => disjoint_left.mp (hc i).1 h he
      simp [value_lc,chi,miss]
    · simpa [C,hz] using (outside e he).symm
  · intro hz
    let S := univ.filter (fun e => lc C l e ≠ 0)
    have inner : S ⊆ F := by
      intro e he; by_contra ho; exact (mem_filter.mp he).2 (by rw [outside e ho,hz]; rfl)
    have read (e) : chi S e = lc C l e := by
      have cases : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
      rcases cases (lc C l e) with he|he <;> simp [S,chi,he]
    have even : EvenEdges G S := by
      intro v
      rw [boundary_chi]
      simp_rw [read,value_lc,sum_mul]
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      simp only [mul_assoc,← mul_sum,← boundary_chi]
      rw [(info i).2 v,mul_zero]
    have empty := ind S inner even
    ext e
    simpa [empty,chi,C] using (read e).symm

/-- Every indexed family of cycles in the subdivided positive quotient
has a family of original simple cycles with exactly the same binary rank. -/
theorem sample_cycle_rank (G : Edges m n) (F Z : Finset (Fin m)) (ind : Independent G F) (sub : F ⊆ Z)
    (d : Fin (Fintype.card (PosEdges Z)) → ℕ)
    (out : I → ↥(cycles (unitGraph (quotientCode G F Z) d))) :
    ∃ orig : I → ↥(cycles G), binaryRank (fun i => (orig i).val) = binaryRank (fun i => (out i).val) ∧
      ∀ i, (orig i).val \ F = retained Z (((labelledCycleEquiv (quotientCode G F Z) d).symm (out i)).val) := by
  let H := quotientCode G F Z
  let C (i : I) := (labelledCycleEquiv H d).symm (out i)
  let S (i : I) := retained Z (C i).val
  have even (i : I) : QuotientEven G F (S i) :=
    ⟨quotient_disjoint F Z sub _,(quotient_circuit G F Z (C i).property).2.1⟩
  let orig (i : I) : ↥(cycles G) := ⟨forestLift G F (S i), forestLift_cycle ind (even i).1
    (quotient_circuit G F Z (C i).property)⟩
  refine ⟨orig,?_,fun i => (forestLift_spec (even i)).1⟩
  have key (i : I) : (out i).val =
      (lift d (C i).val).map (Fintype.equivFin (Seg d)).toEmbedding := by
    exact (congrArg Subtype.val ((labelledCycleEquiv H d).apply_symm_apply (out i))).symm
  calc
    binaryRank (fun i => (orig i).val) = binaryRank S := forest_contraction_rank ind S even
    _ = binaryRank (fun i => (C i).val) := embedding_rank _ _
    _ = binaryRank (fun i => lift d (C i).val) := (subdivision_rank _ d).symm
    _ = binaryRank (fun i => (out i).val) := by simp_rw [key]; exact (embedding_rank _ _).symm

end
end DistinctCycleLengths.Mesh.EarCount
