module

public import DistinctCycleLengths.MeshRounding
public import Mathlib.MeasureTheory.Measure.Sum

/-! The same rounding conclusion for a measure over all finite graph types.
Finite subfamilies exhaust both summable budgets. The optimal finite LP
removes the need to choose compatible maximizers along this exhaustion. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset MeasureTheory MetricFamily BlockSplit Filter
open scoped Classical BigOperators Topology
noncomputable section
variable {ι : Type*} (F : MetricFamily ι)

def typeRank (i : ι) : ℝ := (F.edges i + 1 - F.vertices i : ℕ) * (F.law i).real Set.univ
def typeCost (i : ι) : ℝ := ∫ l, lengthOn univ l ∂F.law i
def typeCycles (i : ι) : Measure ℝ := ∑ C ∈ cycles (F.graph i), (F.law i).map (lengthOn C)

def finitePart (s : Finset ι) : MetricFamily ↥s :=
  ⟨fun i => F.edges i,fun i => F.vertices i,fun i => F.graph i,fun i => F.law i⟩

/-- The full cycle measure may sum measures on countably many graph types.
The two input budgets are the actual integrals summed over these types. -/
theorem mesh_rounding_of_hasSum {k : ℕ} (hk : 0 < k) (h : F.Admissible)
    (cap : Measure.sum (typeCycles F) ≤ volume) (bounded : ∀ i, BoundedBlocks (F.graph i) k)
    {R M : ℝ} (r : HasSum (typeRank F) R) (cost : HasSum (typeCost F) M) :
    2*R - M - 2/(k:ℝ) ≤ meshValue k := by
  have part (s : Finset ι) : 2*(∑ i ∈ s, (typeRank F) i) - (∑ i ∈ s, (typeCost F) i) -
      2/(k:ℝ) ≤ meshValue k := by
    have cap_s : (finitePart F s).cycleMeasure ≤ volume := by
      apply le_trans _ cap
      intro A
      change (∑ i : ↥s, (typeCycles F) i) A ≤ Measure.sum (typeCycles F) A
      rw [Measure.finsetSum_apply, sum_coe_sort s (fun i => (typeCycles F) i A)]
      exact (ENNReal.sum_le_tsum _).trans (Measure.le_sum_apply _ _)
    have low := mesh_rounding (finitePart F s) hk (fun i => h i) cap_s (fun i => bounded i)
    change 2*(∑ i : ↥s, (typeRank F) i) - (∑ i : ↥s, (typeCost F) i) - 2/(k:ℝ) ≤ meshValue k at low
    simpa only [sum_coe_sort] using low
  exact le_of_tendsto' (((r.const_mul 2).sub cost).sub_const (2/(k:ℝ))) part

/-- A column is active only at nonnegative physical profit. -/
theorem profitable_maximizer {k : ℕ} (hk : 0 < k) :
    ∃ y ∈ feasible (@multiplicity k), objective blockRank blockEdges k y = meshValue k ∧
      ∀ b, 0 < y b → blockEdges b ≤ 2*k*blockRank b := by
  obtain ⟨z,hz,hm⟩ := meshValue_attained k
  let keep (b : MeshBlock k) := blockEdges b ≤ 2*k*blockRank b
  let y (b : MeshBlock k) := if keep b then z b else 0
  have le (b : MeshBlock k) : y b ≤ z b := by by_cases hb : keep b <;> simp [y,hb,hz.1 b]
  have hy : y ∈ feasible multiplicity := by
    refine ⟨fun b => by by_cases hb : keep b <;> simp [y,hb,hz.1 b],fun j => ?_⟩
    exact (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (le b) (Nat.cast_nonneg _)).trans (hz.2 j)
  have gain : objective blockRank blockEdges k z ≤ objective blockRank blockEdges k y := by
    apply sum_le_sum
    intro b _
    by_cases hb : keep b
    · simp [y,hb]
    · have kp : 0 < (k:ℝ) := by exact_mod_cast hk
      have bad : ((2*k*blockRank b : ℕ) : ℝ) < (blockEdges b:ℝ) := by exact_mod_cast Nat.lt_of_not_ge hb
      have neg : 2*(blockRank b:ℝ)/k - (blockEdges b:ℝ)/(k:ℝ)^2 ≤ 0 := by
        push_cast at bad
        field_simp
        nlinarith
      simp [y,hb,mul_nonpos_of_nonpos_of_nonneg neg (hz.1 b)]
  have upper : objective blockRank blockEdges k y ≤ meshValue k := by
    obtain ⟨a,_,maximal⟩ := exists_maximizer (@multiplicity k) catalogue_uses_slot blockRank blockEdges k
    apply le_csSup (s := objective (@blockRank k) blockEdges k '' feasible multiplicity)
      ⟨objective blockRank blockEdges k a,?_⟩ (Set.mem_image_of_mem _ hy)
    rintro _ ⟨w,hw,rfl⟩; exact maximal _ hw
  refine ⟨y,hy,le_antisymm upper (hm ▸ gain),fun b hb => ?_⟩
  by_contra fail
  have h' : ¬keep b := fail
  simp [y,h'] at hb

theorem rounding_of_hasSum {k : ℕ} (hk : 0 < k) (h : F.Admissible)
    (cap : Measure.sum (typeCycles F) ≤ volume) (bounded : ∀ i, BoundedBlocks (F.graph i) k)
    {R M : ℝ} (rank : HasSum (typeRank F) R) (cost : HasSum (typeCost F) M) :
    ∃ y ∈ feasible (@multiplicity k),
      2*R-M-2/(k:ℝ) ≤ objective blockRank blockEdges k y ∧
      ∀ b, 0 < y b → blockEdges b ≤ 2*k*blockRank b := by
  obtain ⟨y,hy,val,active⟩ := profitable_maximizer hk
  exact ⟨y,hy,val ▸ mesh_rounding_of_hasSum F hk h cap bounded rank cost,active⟩

end
end DistinctCycleLengths.Mesh.Poisson
