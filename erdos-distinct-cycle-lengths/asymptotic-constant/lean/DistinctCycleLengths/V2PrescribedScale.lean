module

public import DistinctCycleLengths.V2PrescribedAssembly
public import DistinctCycleLengths.SeedBound
public import Mathlib.Analysis.Asymptotics.Defs

/-! Uniform estimates for converting the explicit collision loss in
Proposition 8.2 into the asserted order of magnitude. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Filter Real Asymptotics
open scoped Topology Classical
noncomputable section

def prescribedScale (n : ℕ) : ℝ := (extremalEdges n:ℝ) / (maxRank n:ℝ)

/-- Finite inequalities valid at every order with positive extremal rank. -/
theorem prescribed_scale_bounds {n : ℕ} (hn : 0 < n) (hr : 0 < maxRank n) :
    1 ≤ prescribedScale n ∧ (extremalEdges n:ℝ) ≤ 4*(prescribedScale n)^2 ∧
      (extremalEdges n:ℝ) ≤ n + 2*Real.sqrt (extremalEdges n) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨G,hd,hm⟩ := extremal_attained n
  have conn := extremal_connected hd hm
  have eqr : rank G = maxRank n := by simp [rank,maxRank,hm]
  have rle : maxRank n ≤ extremalEdges n := by unfold maxRank; omega
  have mp : 0 < extremalEdges n := hr.trans_le rle
  have mr : (0:ℝ) < extremalEdges n := by exact_mod_cast mp
  have rp : (0:ℝ) < maxRank n := by exact_mod_cast hr
  have rankBound := rank_le_twice_sqrt_sub_one conn hd (hm ▸ mp)
  rw [eqr,hm] at rankBound
  have rankIdentity := rank_eq_of_connected conn
  rw [eqr,hm] at rankIdentity
  refine ⟨(one_le_div rp).mpr (by exact_mod_cast rle),?_,by linarith⟩
  have sq := pow_le_pow_left₀ rp.le (show (maxRank n:ℝ) ≤ 2*Real.sqrt (extremalEdges n) by linarith) 2
  rw [mul_pow,Real.sq_sqrt mr.le] at sq
  unfold prescribedScale
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos rp)]
  nlinarith only [mul_le_mul_of_nonneg_left sq mr.le]

/-- All eventual geometric side conditions follow from v=o(m); the
rank bound already implies m≤4s². The threshold s can be chosen in advance. -/
theorem prescribed_eventual_geometry (v : ℕ → ℕ) (S : ℝ)
    (hv : (fun n => (v n:ℝ)) =o[atTop] (fun n => (extremalEdges n:ℝ))) :
    ∀ᶠ n in atTop, 0 < n ∧ 0 < maxRank n ∧ 1 ≤ prescribedScale n ∧ S ≤ prescribedScale n ∧
      (extremalEdges n:ℝ) ≤ 4*prescribedScale n^2 ∧
      (v n:ℝ) ≤ (extremalEdges n:ℝ)/8 ∧
      ((extremalEdges n:ℝ)/2 + 1) ≤ (n:ℝ) - (v n:ℝ) := by
  have small := hv.bound (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (4*max S 0^2+256)
  filter_upwards [small,eventually_ge_atTop (leastOrder 1),eventually_ge_atTop (N+1)] with n vs thresh large
  have hn : 0 < n := by omega
  have hr : 0 < maxRank n := (rank_threshold (all_ranks_realizable 1) hn).mpr thresh
  have nm : n ≤ extremalEdges n := by unfold maxRank at hr; omega
  have nn : (N:ℝ) ≤ extremalEdges n := by exact_mod_cast (show N ≤ extremalEdges n by omega)
  have hvs : (v n:ℝ) ≤ (extremalEdges n:ℝ)/8 := by
    simpa only [Real.norm_eq_abs,Nat.abs_cast,one_div,mul_comm,div_eq_mul_inv,one_mul] using vs
  obtain ⟨s1,mBound,nBound⟩ := prescribed_scale_bounds hn hr
  have hh : 256 ≤ (extremalEdges n:ℝ) := by nlinarith [sq_nonneg (max S 0)]
  have root := Real.sqrt_nonneg (extremalEdges n:ℝ)
  have rootEq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (extremalEdges n))
  have bigRoot : 16 ≤ Real.sqrt (extremalEdges n:ℝ) := by nlinarith
  have far : 2*Real.sqrt (extremalEdges n:ℝ) ≤ (extremalEdges n:ℝ)/8 := by
    nlinarith [mul_nonneg root (sub_nonneg.mpr bigRoot)]
  refine ⟨hn,hr,s1,?_,mBound,hvs,by linarith⟩
  by_contra! low
  have sq := mul_self_lt_mul_self (show 0 ≤ prescribedScale n by linarith) (low.trans_le (le_max_left S 0))
  nlinarith

/-- The finite loss has the scale claimed in the article once log T≥1. -/
theorem prescribed_collision_loss {m s T : ℝ} (hs : 0 < s)
    (hT : 1 ≤ T) (hl : 1 ≤ Real.log T) (cost : m ≤ 4*s^2) :
    m*(2*Real.log T/(s*T)) + (1+s*T/(2*Real.log T))/T^2 ≤ 1+9*s*Real.log T/T := by
  have tp : 0 < T := zero_lt_one.trans_le hT
  have lp : 0 < Real.log T := zero_lt_one.trans_le hl
  have head : m*(2*Real.log T/(s*T)) ≤ 8*s*Real.log T/T := by
    calc _ ≤ 4*s^2*(2*Real.log T/(s*T)) :=
          mul_le_mul_of_nonneg_right cost (by positivity)
         _ = _ := by field_simp; ring
  have geom : (1+s*T/(2*Real.log T))/T^2 ≤ 1+s*Real.log T/T := by
    have one : 1/T^2 ≤ 1 := (div_le_one (sq_pos_of_pos tp)).mpr (one_le_pow₀ hT)
    have small : 1/(2*Real.log T) ≤ Real.log T := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 1 by norm_num) hl])
    have scaled := mul_le_mul_of_nonneg_left small (div_pos hs tp).le
    have eq : (1+s*T/(2*Real.log T))/T^2 = 1/T^2 + (s/T)*(1/(2*Real.log T)) := by field_simp
    rw [eq]
    linarith [show s/T*Real.log T = s*Real.log T/T by ring]
  linarith [show 8*s*Real.log T/T + s*Real.log T/T = 9*s*Real.log T/T by ring]

/-- A concrete integral path length for the vertex-removal argument. -/
theorem prescribed_chunk {n v : ℕ} (hr : 0 < maxRank n) (hs : 64 ≤ prescribedScale n)
    (room : (extremalEdges n:ℝ)/2 + 1 ≤ (n:ℝ)-(v:ℝ)) :
    ∃ L : ℕ, 1 ≤ L ∧ 1 ≤ n-v ∧ (8*maxRank n+1)*(L+1) ≤ n-v ∧
      ((v/L:ℕ):ℝ) ≤ 64*(v:ℝ)/prescribedScale n := by
  let r := maxRank n
  let s := prescribedScale n
  let L := ⌊s/32⌋₊
  have sp : 0 < s := by dsimp only [s]; linarith
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have oneR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have exactScale : (r:ℝ)*s = extremalEdges n := by
    dsimp only [r,s,prescribedScale]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')
  have high : (L:ℝ) ≤ s/32 := Nat.floor_le (by positivity)
  have low : s/32 < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have low' : s/64 ≤ (L:ℝ) := by change 64 ≤ s at hs; linarith
  have lp : 0 < (L:ℝ) := (div_pos sp (by norm_num)).trans_le low'
  have vlt : v < n := by
    exact_mod_cast (show (v:ℝ) < n by linarith [Nat.cast_nonneg (α := ℝ) (extremalEdges n)])
  refine ⟨L,by exact_mod_cast Nat.cast_pos.mp lp,by omega,?_,?_⟩
  · have p1 := mul_le_mul_of_nonneg_left high rp.le
    have p2 := mul_le_mul_of_nonneg_left hs rp.le
    have p3 := mul_le_mul_of_nonneg_right oneR sp.le
    have spaceBound : (8*(r:ℝ)+1)*((L:ℝ)+1) ≤ (n:ℝ)-v := by
      change (r:ℝ)*s = _ at exactScale
      change (r:ℝ)*64 ≤ (r:ℝ)*s at p2
      nlinarith only [high,p1,p2,p3,exactScale,room]
    rw [← Nat.cast_sub vlt.le] at spaceBound
    exact_mod_cast spaceBound
  · have ineq : ((v/L:ℕ):ℝ)*(L:ℝ) ≤ v := by exact_mod_cast Nat.div_mul_le_self v L
    rw [le_div_iff₀ sp]
    have h := mul_le_mul_of_nonneg_left low' (Nat.cast_nonneg (α := ℝ) (v/L))
    nlinarith


end
end DistinctCycleLengths.V2
