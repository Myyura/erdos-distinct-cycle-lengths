import Q4.Candidate.InsertionBitRuntime

/-! A uniform polynomial bound on the actual insertion evaluator. The single
parameter bounds the unary point counts and the actual input word lengths;
it is not a declared execution budget. -/
namespace Q4.Candidate.InsertionBit
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.UniformInsertion

theorem batchBudget_polynomial (M O R L N : ℕ) (hN : 1≤N)
    (hM : M≤N) (hO : O≤N) (hR : R≤N) (hL : L≤N) :
    batchBudget M O R L≤10000000000000000*N^11 := by
  let m := gridSide M
  have hN2 : N≤N^2 := by nlinarith
  have h1 : 1≤N^2 := by nlinarith
  have hm : m≤4*N^2 := by
    dsimp [m,gridSide]
    have hmm : M*M≤N*N := Nat.mul_self_le_mul_self hM
    nlinarith
  have hb : L+m+1≤6*N^2 := by omega
  have hw : coordinateWidth L m≤34*N^2 := by dsimp [coordinateWidth]; omega
  have hp : predicateBudget (coordinateWidth L m)≤10000000000*N^4 := by
    have hh : 8*coordinateWidth L m+12≤284*N^2 := by omega
    calc
      predicateBudget (coordinateWidth L m)≤100000*(284*N^2)^2 := by
        dsimp [predicateBudget]; gcongr
      _ ≤ 10000000000*N^4 := by ring_nf; omega
  have h4 : 1≤N^4 := one_le_pow₀ hN
  have h6 : 1≤N^6 := one_le_pow₀ hN
  have h8 : 1≤N^8 := one_le_pow₀ hN
  have h10 : 1≤N^10 := one_le_pow₀ hN
  have ha : admissibleBudget (O+R) (coordinateWidth L m)≤180000000000*N^6 := by
    have hsum : O+R+1≤3*N := by omega
    have hp' : predicateBudget (coordinateWidth L m)+10≤20000000000*N^4 := by omega
    calc
      admissibleBudget (O+R) (coordinateWidth L m) ≤ (3*N)^2*(20000000000*N^4) := by
        unfold admissibleBudget
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hsum 2) hp'
      _ = 180000000000*N^6 := by ring
  have hc : coordinateCost L m≤400000000*N^4 := by
    have hh : 4*(L+m+1)+17≤41*N^2 := by omega
    calc
      coordinateCost L m ≤ 200000*(41*N^2)^2 := by
        unfold coordinateCost; gcongr
      _ ≤ 400000000*N^4 := by ring_nf; omega
  have hmp : m+1≤5*N^2 := by omega
  have hcs : candidatesBudget L m≤20000000000*N^8 := by
    have hc' : coordinateCost L m+50≤800000000*N^4 := by omega
    calc
      candidatesBudget L m≤(5*N^2)^2*(800000000*N^4) := by
        unfold candidatesBudget
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hmp 2) hc'
      _ = 20000000000*N^8 := by ring
  have hside : 100*(m+1)^2≤2500*N^4 := by
    calc
      100*(m+1)^2≤100*(5*N^2)^2 := by gcongr
      _ = 2500*N^4 := by ring
  have hscan : m^2*(admissibleBudget (O+R) (coordinateWidth L m)+2)≤3200000000000*N^10 := by
    have ha' : admissibleBudget (O+R) (coordinateWidth L m)+2≤200000000000*N^6 := by omega
    calc
      m^2*(admissibleBudget (O+R) (coordinateWidth L m)+2)≤(4*N^2)^2*(200000000000*N^6) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) ha'
      _ = 3200000000000*N^10 := by ring
  have h48 : N^4≤N^8 := pow_le_pow_right₀ hN (by omega)
  have h810 : N^8≤N^10 := pow_le_pow_right₀ hN (by omega)
  have hch : chooseBudget (O+R) L m+3≤4000000000000*N^10 := by
    unfold chooseBudget
    omega
  have hmul := Nat.mul_le_mul hR hch
  have h11 : 1≤N^11 := one_le_pow₀ hN
  dsimp [batchBudget]
  change R*(chooseBudget (O+R) L m+3)+1≤_
  calc
    R*(chooseBudget (O+R) L m+3)+1≤N*(4000000000000*N^10)+1 := Nat.add_le_add_right hmul 1
    _ ≤ 10000000000000000*N^11 := by nlinarith [show N*N^10=N^11 by ring]

theorem batch_steps_polynomial (M : ℕ) (delta : RawRat) (old rs : List RawPoint) (L N : ℕ)
    (hN : 1≤N) (hM : M≤N) (hoN : old.length≤N) (hrN : rs.length≤N) (hLN : L≤N)
    (hd : delta.Valid) (ho : ∀a∈old,a.Valid) (hr : ∀r∈rs,r.Valid)
    (hwo : ∀a∈old,a.width≤L) (hwr : ∀r∈rs,r.width≤L) (hwd : delta.width≤L) :
    (batch M delta old rs).steps≤10000000000000000*N^11 := by
  have hw : ∀a∈old,a.width≤coordinateWidth L (gridSide M) := by
    intro a ha
    have hh := hwo a ha
    dsimp [coordinateWidth]
    omega
  exact (batch_steps M delta old rs L hd ho hr hw hwr hwd).trans
    (batchBudget_polynomial M old.length rs.length L N hN hM hoN hrN hLN)

#print axioms batchBudget_polynomial
#print axioms batch_steps_polynomial
end Q4.Candidate.InsertionBit
