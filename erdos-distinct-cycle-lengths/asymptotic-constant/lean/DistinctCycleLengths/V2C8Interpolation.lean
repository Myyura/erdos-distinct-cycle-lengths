module
public import DistinctCycleLengths.V2C8Raw
public import DistinctCycleLengths.V2DiagonalKnots

/-! The integer tests implement convex interpolation at the shared rational
knots. No logarithm approximation occurs on an individual graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
noncomputable section

private theorem knotValues (i : Fin 99) :
    knots[i].w = ((V2C8Raw.knotAt i.val).1:ℚ)/V2C8Raw.xScale ∧
    knots[i].h = ((V2C8Raw.knotAt i.val).2:ℚ)/V2C8Raw.hScale := by
  fin_cases i <;> decide +kernel

private theorem interpolate_nat (a b h k n d X T q : ℚ) (dd : 0<d) (xx : 0<X) (tt : 0<T)
    (ab : a < b) (lo : d*a ≤ n*X) (hi : n*X ≤ d*b)
    (pay : q*(d*(b-a)) ≤ h*(d*b-n*X) + k*(n*X-d*a))
    (l : Attains (a/X) (h/T)) (r : Attains (b/X) (k/T)) : Attains (n/d) (q/T) := by
  have dp := mul_pos dd (sub_pos.mpr ab)
  let t := (d*b-n*X)/(d*(b-a))
  apply interpolate (t:=t) l r (div_nonneg (sub_nonneg.mpr hi) dp.le) ?_ ?_ ?_
  · exact (div_le_one dp).mpr (by linarith)
  · dsimp [t]; field_simp [dd.ne',xx.ne',(sub_pos.mpr ab).ne']; ring
  · have id : t*(h/T)+(1-t)*(k/T) =
        (h*(d*b-n*X)+k*(n*X-d*a))/(T*(d*(b-a))) := by
      dsimp [t]; field_simp [tt.ne',dd.ne',(sub_pos.mpr ab).ne']; ring
    rw [id]
    apply (div_le_div_iff₀ tt (mul_pos tt dp)).mpr
    linarith only [mul_le_mul_of_nonneg_left pay tt.le]

theorem amount_paid {d c : ℕ} (hd : 0<d) (ok : V2C8Raw.amount d c = true) :
    Attains ((V2C8Raw.weight c:ℚ)/d) ((V2C8Raw.height c:ℚ)/V2C8Raw.hScale) := by
  let i : Fin 98 := ⟨V2C8Raw.band c,Nat.mod_lt _ (by decide)⟩
  let l := V2C8Raw.knotAt i.castSucc.val
  let r := V2C8Raw.knotAt i.succ.val
  have h := ok
  change ((_ && _ && _ && _) = true) at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  change ((l.1 < r.1 ∧ d*l.1 ≤ V2C8Raw.weight c*V2C8Raw.xScale) ∧
    V2C8Raw.weight c*V2C8Raw.xScale ≤ d*r.1) ∧
    V2C8Raw.height c*(d*(r.1-l.1)) ≤ l.2*(d*r.1-V2C8Raw.weight c*V2C8Raw.xScale) +
      r.2*(V2C8Raw.weight c*V2C8Raw.xScale-d*l.1) at h
  have first := allKnots i.castSucc
  rw [(knotValues i.castSucc).1,(knotValues i.castSucc).2] at first
  have second := allKnots i.succ
  rw [(knotValues i.succ).1,(knotValues i.succ).2] at second
  apply interpolate_nat l.1 r.1 l.2 r.2 _ _ _ _ _
      (by exact_mod_cast hd) (by decide +kernel) (by decide +kernel) (by exact_mod_cast h.1.1.1)
      (by exact_mod_cast h.1.1.2) (by exact_mod_cast h.1.2) _ first second
  have co := (Nat.cast_le (α:=ℚ)).mpr h.2
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h.1.1.1.le,Nat.cast_sub h.1.2,
    Nat.cast_sub h.1.1.2] using co
end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
