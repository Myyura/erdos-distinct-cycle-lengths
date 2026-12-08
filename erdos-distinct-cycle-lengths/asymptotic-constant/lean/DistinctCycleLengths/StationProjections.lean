module
public import DistinctCycleLengths.RateTest
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Binary projections on the private edge sets of stations. A basis of d
cycles that visit at most two stations each supplies at most 2d generators
in total for all station projections. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh.EarCount
open scoped Classical

variable {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq E]

theorem projected_count_budget (c : I → Finset E) (edges : J → Finset E)
    (two : ∀ i, (univ.filter (fun j => (c i ∩ edges j).Nonempty)).card ≤ 2) :
    ∃ d : J → ℕ, (∑ j,d j) ≤ 2*binaryRank c ∧
      ∀ j, (insert ∅ (univ.image (fun i => c i ∩ edges j))).card ≤ 2^(d j) := by
  let v := fun i => chi (c i)
  obtain ⟨K,f,inj,span,ind⟩ := exists_linearIndependent' (ZMod 2) v
  let : Finite K := Finite.of_injective f inj
  let : Fintype K := Fintype.ofFinite K
  have size : Fintype.card K = binaryRank c := by
    rw [← finrank_span_eq_card ind,span]; rfl
  let B (j : J) := univ.filter (fun a : K => (c (f a) ∩ edges j).Nonempty)
  refine ⟨fun j => (B j).card,?_,?_⟩
  · calc
      _ = ∑ j, ∑ a : K, if (c (f a) ∩ edges j).Nonempty then 1 else 0 := by simp only [B,card_filter]
      _ = ∑ a : K, (univ.filter (fun j => (c (f a) ∩ edges j).Nonempty)).card := by
        rw [sum_comm]; simp only [card_filter]
      _ ≤ ∑ _ : K, 2 := sum_le_sum (fun a _ => two (f a))
      _ = _ := by simp [size,Nat.mul_comm]
  · intro j
    let out (i : I) := c i ∩ edges j
    let combos (w : ↥(B j) → ZMod 2) : Finset E :=
      (edges j).filter (fun e => ∑ b : ↥(B j), w b * v (f b.val) e ≠ 0)
    have image (i : I) : ∃ w, combos w = out i := by
      have mem : v i ∈ Submodule.span (ZMod 2) (Set.range (v ∘ f)) := by
        rw [span]
        exact Submodule.subset_span ⟨i,rfl⟩
      obtain ⟨a,eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
      refine ⟨fun b => a b.val,?_⟩
      ext e
      by_cases he : e ∈ edges j
      · have total : ∑ z : K, a z * v (f z) e = v i e := by
          simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun eq e
        have zero (z : K) (hz : z ∉ B j) : a z * v (f z) e = 0 := by
          have miss : e ∉ c (f z) := fun inC => hz (mem_filter.mpr ⟨mem_univ _,e,mem_inter.mpr ⟨inC,he⟩⟩)
          simp [v,chi,miss]
        have same : ∑ b : ↥(B j), a b.val * v (f b.val) e = v i e := by
          rw [sum_coe_sort (B j) (fun z => a z * v (f z) e)]
          exact (sum_subset (subset_univ _) (fun z _ hz => zero z hz)).trans total
        simp only [combos,mem_filter,out,mem_inter,he,true_and,and_true,same]
        simp [v,chi]
      · simp [combos,out,he]
    have sub : insert ∅ (univ.image out) ⊆ univ.image combos := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_image.mpr ⟨0,mem_univ _,by simp [combos]⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      obtain ⟨w,eq⟩ := image i
      exact mem_image.mpr ⟨w,mem_univ _,eq⟩
    have le := (card_le_card sub).trans card_image_le
    simpa [out,Fintype.card_pi_const] using le

end DistinctCycleLengths.Stations
