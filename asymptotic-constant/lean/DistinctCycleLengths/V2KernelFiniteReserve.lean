module
public import DistinctCycleLengths.V2KernelCotreeCharacters
public import DistinctCycleLengths.V2KernelCutSourceReduction
public import DistinctCycleLengths.V2LogInterval

/-! Rational scores and physical cotree characters for finite entropy
sources. Each row uses a lower logarithmic bound on a dyadic interval. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.EarCount Mesh.Subdivision V2XorCatalogue V2CutCatalogue
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def finiteEntropyLower (w : ℚ) (s : ℕ) : ℚ :=
  w*((8/3-1699/2000)+(1699/2000)*(s+unitLogLower ((2^s*w)⁻¹) 2/(7/10)))

theorem finiteEntropyLower_le (w : ℚ) (s : ℕ) (pos : 0<w) (band : 2^s*w≤1) :
    (finiteEntropyLower w s:ℝ)≤entropyValue w := by
  have powpos : 0<(2:ℚ)^s*w := mul_pos (by positivity) pos
  have lower : 1≤((2:ℚ)^s*w)⁻¹ := (one_le_inv₀ powpos).mpr band
  have bounds := (unitLog_bounds _ lower 2).1
  have nn : 0≤unitLogLower ((2^s*w)⁻¹) 2 := by
    unfold unitLogLower logPartial
    have diff := sub_nonneg.mpr lower
    positivity
  have wp : 0<(w:ℝ) := by exact_mod_cast pos
  have lp := Real.log_pos (by norm_num : 1<(2:ℝ))
  have log2 : Real.log 2≤7/10 := by linarith only [Real.log_two_lt_d9]
  have q : 0≤(unitLogLower ((2^s*w)⁻¹) 2:ℝ) := by exact_mod_cast nn
  have quot : (unitLogLower ((2^s*w)⁻¹) 2:ℝ)/(7/10) ≤
      Real.log (↑(((2:ℚ)^s*w)⁻¹):ℝ)/Real.log 2 := by
    apply le_trans _ (div_le_div_of_nonneg_right bounds lp.le)
    exact div_le_div_of_nonneg_left q lp log2
  push_cast at quot
  rw [Real.log_inv,Real.log_mul (by positivity) wp.ne',Real.log_pow] at quot
  unfold finiteEntropyLower entropyValue kappa
  push_cast
  have shifted : (s:ℝ)+(unitLogLower ((2^s*w)⁻¹) 2:ℝ)/(7/10) ≤ -Real.log w/Real.log 2 := by
    field_simp [lp.ne'] at quot ⊢
    linarith only [quot]
  convert mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left shifted
    (by norm_num : (0:ℝ)≤1699/2000)) (8/3-1699/2000)) wp.le using 1 <;> ring

variable {m n : ℕ} (G : Edges m n)

/-- A rational table on actual, pairwise distinct simple cycles supplies
the full character reserve required by a kernel. -/
theorem finite_cotree_reserve {k : ℕ} (C : Fin k → Finset (Fin m))
    (valid : ∀ i,Circuit G (C i)) (unique : Function.Injective C)
    (w : Fin k → ℚ) (s : Fin k → ℕ) (bound : ∀ i,0<w i ∧ w i≤1/2)
    (band : ∀ i,2^(s i)*w i≤1)
    (unit : ∀ e,(∑ i,if e∈C i then w i else 0)=1)
    (tree : Finset (Fin m)) (side : Fin m → Finset (Fin n)) (cuts : isolates G tree side)
    (fs : List (Fin m × ℕ)) (basis : ∀ p∈fs,EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree={p.1})
    (cover : ∀ e ∉ tree,e∈fs.map Prod.fst)
    (odd : ∀ A⊆treeᶜ,A.Nonempty → 1≤∑ i,if chordParity A (C i)≠0 then w i else 0)
    (score : 2*((m:ℚ)-n+1)+((m:ℚ)-n-1)*(1097/6000)≤∑ i,finiteEntropyLower (w i) (s i)) :
    HasReserve G 0 := by
  let P : Payment G := ⟨Fin k,inferInstance,C,valid,unique,fun i _ => ⟨w i,0⟩⟩
  refine ⟨P,⟨?_,?_,?_⟩,?_⟩
  · intro _ e
    have u := congrArg (Rat.castHom ℝ) (unit e)
    simpa [P,Payment.load,apply_ite] using u
  · intro i _
    change 0≤(w i:ℝ) ∧ (w i:ℝ)≤1/2
    constructor
    · exact_mod_cast (bound i).1.le
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr (bound i).2
  · intro _ χ a nz
    have checked := all_character_load_of_cotree G tree side cuts fs basis cover C (fun i => (valid i).2.1)
      (fun i => (w i:ℝ)) (by
        intro A sub ne
        have test := (Rat.cast_le (K:=ℝ)).mpr (odd A sub ne)
        simpa only [Rat.cast_one,Rat.cast_sum,apply_ite,Rat.cast_zero] using test) χ a nz
    exact checked.trans_eq (sum_congr rfl (fun i _ => by by_cases h : χ (C i)=0 <;> simp [P,h]))
  · intro _
    have q := (Rat.cast_le (K:=ℝ)).mpr score
    push_cast at q
    have weights := sum_le_sum (s:=univ) (fun i _ => finiteEntropyLower_le _ _ (bound i).1 (band i))
    change 0≤(∑ i,entropyValue (w i))-scoreBaseline ((Fintype.card (Fin m):ℝ)-Fintype.card (Fin n)+1)
    rw [Fintype.card_fin,Fintype.card_fin]
    unfold scoreBaseline
    linarith only [q,weights]

end
end DistinctCycleLengths.V2.TwoState.Hull
