module
public import DistinctCycleLengths.CentroidRimVariations

/-! Constants in the large-rank rigid-centroid reduction. The first
pass makes the rim rank a small fraction of b. The second pass charges
it to arbitrary path choices at pairs of retained spokes. -/
@[expose] public section
namespace DistinctCycleLengths.Structure

theorem preliminary_rim_bound {s a b K u q : ℝ} (K0 : 0≤K) (a0 : 0≤a) (u0 : 0≤u)
    (rank : s≤b) (large : 1024*(K+a+1)≤s) (cap : q≤K*b^2)
    (one : (s/2)^2*u ≤ 2*q) (two : (s-2*a)*u*(b/2-s) ≤ 2*q) :
    u ≤ b/8 := by
  have sp : 0<s := by linarith
  have bp := sp.trans_le rank
  by_cases high : b≤4*s
  · have order := pow_le_pow_left₀ bp.le high 2
    have bound : (s/2)*(s/2)*u ≤ 2*K*(4*s)^2 := by
      nlinarith only [one,cap,mul_le_mul_of_nonneg_left order K0]
    have cancel : u≤128*K := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos sp)).mp
      nlinarith only [bound]
    linarith
  · have small : s≤b/4 := by linarith
    have l' : s/2≤s-2*a := by linarith
    have m' : b/4≤b/2-s := by linarith
    have product := mul_le_mul l' m' (by positivity) (by linarith)
    have scaled : s*u ≤ 16*K*b := by
      apply (mul_le_mul_iff_left₀ bp).mp
      nlinarith only [mul_le_mul_of_nonneg_right product u0,two,cap]
    apply (mul_le_mul_iff_right₀ sp).mp
    nlinarith only [scaled,mul_le_mul_of_nonneg_right (show 128*K≤s by linarith) bp.le]

theorem final_rim_bound {s a b K u q z paths pairs : ℝ} (K0 : 0≤K) (a0 : 0≤a)
    (u0 : 0≤u) (rank : s≤b) (large : 1024*(K+a+1)≤s)
    (cap : q≤K*b^2) (first : u≤b/8) (sum : z=b+1-a-u)
    (spokes : z≤paths) (count : paths*(z-(b+1)/2) ≤ 2*pairs)
    (vary : (1+u)*pairs ≤ q) :
    u ≤ 16*K ∧ paths ≤ 8*K*b := by
  have bp : 0<b := by linarith
  have zlow : b/2≤z := by linarith
  have gap : b/4≤z-(b+1)/2 := by linarith
  have pathPos : 0≤paths := by linarith
  have pairsLower : (b/4)*(b/2) ≤ 2*pairs := by
    nlinarith only [mul_le_mul_of_nonneg_left gap pathPos,mul_le_mul_of_nonneg_right (zlow.trans spokes) (show 0≤b/4 by positivity),count]
  have pn : 0≤pairs := by nlinarith only [pairsLower,sq_nonneg b]
  have pu : u*pairs≤q := by nlinarith only [vary,pn]
  constructor
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos bp)).mp
    nlinarith only [mul_le_mul_of_nonneg_right pairsLower u0,pu,cap]
  · apply (mul_le_mul_iff_left₀ bp).mp
    nlinarith only [mul_le_mul_of_nonneg_left gap pathPos,count,vary,
      mul_nonneg u0 pn,cap]

end DistinctCycleLengths.Structure
