module
public import DistinctCycleLengths.PaperCoverageCycleLift
public import DistinctCycleLengths.RateMesh
public import DistinctCycleLengths.CutoffCountable

/-! The countable-source form of Lemma 3.3 with a length- and
rank-preserving lift on every retained mesh column. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset MeasureTheory MetricFamily BlockSplit EarCount Filter
open scoped Classical Topology
variable {I : Type*} (F : MetricFamily I) {k : ℕ}

/-- Every active column has an actual source type and one integer
rounding sample with a common map for all its cycles. -/
def roundedOrigin (b : MeshBlock k) := ∃ (i : I) (a : samples k (F.edges i)),
  Nonempty (RankedCycleMap b.val.2.2 (fun _ => 1) (F.graph i) (fun e => (a e).val))

theorem rounding_with_cycle_maps (hk : 0<k) (adm : F.Admissible) (capacity : Measure.sum (typeCycles F)≤volume)
    (bounded : ∀i,BoundedBlocks (F.graph i) k) {R M : ℝ}
    (rank : HasSum (typeRank F) R) (cost : HasSum (typeCost F) M) :
    ∃ y∈feasible (@multiplicity k),(∀b,0<y b → roundedOrigin F b ∧ blockEdges b≤2*k*blockRank b) ∧
      2*R-M-2/(k:ℝ)≤objective blockRank blockEdges k y := by
  let keep (b : MeshBlock k) := roundedOrigin F b ∧ blockEdges b≤2*k*blockRank b
  obtain ⟨y,hy,supp,maximal⟩ := exists_supported_maximizer keep (@multiplicity k) catalogue_uses_slot blockRank blockEdges k
  refine ⟨y,hy,fun b hb => by by_contra no; exact (supp b no ▸ hb).false,?_⟩
  apply le_of_tendsto' (((rank.const_mul 2).sub cost).sub_const (2/(k:ℝ)))
  intro S
  let H := finitePart F S
  have pos (i : ↥S) : 0<H.vertices i := by
    have conn := (adm i.val).2.1
    rw [connectedOn,decide_eq_true_eq] at conn
    obtain ⟨v,_⟩ := conn.1
    exact Nat.zero_lt_of_lt v.isLt
  obtain ⟨z,hz,support,profit⟩ := rounding_feasible_supported H hk (fun i => adm i.val)
    ((Cutoff.finitePart_cycle_le F S).trans capacity) (roundedOrigin F) (fun i a => by
      obtain ⟨q,hit,slots,bill⟩ := sample_ranked_rows (F.graph i.val) (fun e => (a e).val) hk (pos i) (bounded i.val)
      exact ⟨q,fun b positive => ⟨i.val,a,hit b positive⟩,slots,bill⟩)
  obtain ⟨w,hw,good,gain⟩ := remove_negative hk _ z hz support
  have best := maximal w hw (fun b bad => le_antisymm (le_of_not_gt fun yes => bad (good b yes)) (hw.1 b))
  have le := profit.trans (gain.trans best)
  change 2*(∑ i : ↥S,typeRank F i.val)-(∑ i : ↥S,typeCost F i.val)-2/(k:ℝ)≤_ at le
  simpa only [sum_coe_sort] using le

end DistinctCycleLengths.Mesh.Poisson
