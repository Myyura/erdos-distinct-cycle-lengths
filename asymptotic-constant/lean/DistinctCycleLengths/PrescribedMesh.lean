module
public import DistinctCycleLengths.RawMeshBudget
public import DistinctCycleLengths.RateMesh
public import DistinctCycleLengths.StrictDeficit

/-! The common quantified mesh input for the exhaustion and multistage
matching lemmas, and the deduction of the prescribed-order rate. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter Mesh
open scoped Topology Classical

def RateMesh (k : ℕ) (A δ c B : ℝ) : Prop := ∃ y ∈ feasible (@Mesh.multiplicity k),
  sharpCoefficient^2-A/k ≤ objective blockRank blockEdges k y ∧
  ∀ b, 0<y b → blockEdges b ≤ 2*k*blockRank b ∧
    RateTest b.val.2.2 (δ*(k:ℝ)^2) (c*(k:ℝ)^2) (B*Real.log k)

noncomputable def prescribedMeshIndex (L : ℝ) (n : ℕ) := ⌊L*Paper.logScale n⌋₊

/-- Matching at a prescribed order, with the constant outside the quantifier on L. -/
def PrescribedMeshMatching : Prop := ∀ A : ℝ, 0<A → ∃ b : ℝ, 0<b ∧
  ∀ L : ℝ, 2≤L → ∃ δ c B : ℝ, 0<δ ∧ 0<c ∧ 0<B ∧ ∀ᶠ n : ℕ in atTop,
    RateMesh (prescribedMeshIndex L n) A δ c B →
    Paper.deficit n ≤ b*Real.sqrt n/(prescribedMeshIndex L n:ℝ)

def UniformRateMeshes : Prop := ∃ A : ℝ, 0<A ∧ ∀ δ c B : ℝ, 0<δ → 0<c → 0<B →
    ∀ᶠ k : ℕ in atTop, RateMesh k A δ c B

theorem logScale_atTop : Tendsto (fun n : ℕ => Paper.logScale n) atTop atTop := by
  have l := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll := Real.tendsto_log_atTop.comp l
  exact Real.tendsto_sqrt_atTop.comp (l.atTop_mul_atTop₀ ll)

theorem prescribedIndex_atTop {L : ℝ} (h : 0<L) :
    Tendsto (prescribedMeshIndex L) atTop atTop :=
  tendsto_nat_floor_atTop.comp (logScale_atTop.const_mul_atTop h)

theorem prescribed_rate_of_meshes (matchAt : PrescribedMeshMatching) (supply : UniformRateMeshes) :
    Paper.prescribedOrderRate := by
  refine ⟨strict_prescribed_order,?_⟩
  intro ε he
  obtain ⟨A,pos,produce⟩ := supply
  obtain ⟨b,bp,matchL⟩ := matchAt A pos
  let L := max 2 (2*b/ε)
  have L2 : 2≤L := le_max_left ..
  have Lp : 0<L := lt_of_lt_of_le (by norm_num) L2
  have pay : 2*b ≤ ε*L := by
    rw [mul_comm ε L]
    exact (div_le_iff₀ he).mp (le_max_right 2 _)
  obtain ⟨δ,c,B,dp,cp,big,take⟩ := matchL L L2
  have supplyL := (prescribedIndex_atTop Lp).eventually (produce δ c B dp cp big)
  have late : ∀ᶠ n : ℕ in atTop, Paper.deficit n ≤ ε*Real.sqrt n/Paper.logScale n := by
    filter_upwards [take,supplyL,logScale_atTop.eventually_ge_atTop 1] with n useful actual high
    let u := Paper.logScale n
    let k := prescribedMeshIndex L n
    have up : 0<u := lt_of_lt_of_le zero_lt_one high
    have floor : L*u < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have product : 2≤L*u := by
      exact (show (2:ℝ) = 2*1 by ring) ▸ mul_le_mul L2 high zero_le_one Lp.le
    have kp : (0:ℝ)<k := by linarith only [product,floor]
    have half : L*u ≤ 2*(k:ℝ) := by linarith only [floor,product]
    have factor : b*u ≤ ε*(k:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right pay up.le,mul_le_mul_of_nonneg_left half he.le]
    apply (useful actual).trans
    apply (div_le_div_iff₀ kp up).mpr
    nlinarith only [mul_le_mul_of_nonneg_right factor (Real.sqrt_nonneg n)]
  obtain ⟨n₀,late⟩ := eventually_atTop.mp late
  exact ⟨max 3 n₀,le_max_left ..,fun n hn => late n ((le_max_right ..).trans hn)⟩

end DistinctCycleLengths
