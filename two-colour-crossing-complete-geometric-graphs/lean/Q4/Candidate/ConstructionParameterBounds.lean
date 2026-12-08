import Q4.Candidate.ConstructionUnaryParameters

/-! A common size bound for every scalar supplied to the bit algorithms.
The source-size envelope is the proved bound for the actual copy catalogue. -/
namespace Q4.Candidate.ConstructionParameterBounds
open Q4.Candidate.FreezingParameters Q4.Candidate.EffectiveReduction
open Q4.Candidate.ConstructionUnaryParameters Q4.Candidate.ProgramGeometry
open Q4.Candidate.ProgramCount Q4.Candidate.ConvexBackground
attribute [local irreducible] scale originals frames
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem all_parameters (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) :
    let N := size n hn pi
    let p := specification n
    1≤N ∧ n≤N ∧ p.copies≤N ∧ p.sites≤N ∧ p.scale≤N ∧
      p.width≤N ∧ p.dummy≤N ∧ p.frames≤N ∧ p.originals≤N := by
  let q := copyFactor n
  let S := n*q
  let H := scale S
  let W := H^4
  let D := 512*S*W
  let N := size n hn pi
  have hq : 1≤q := Nat.mul_pos (by decide : 0<(2:ℕ)^4) (Nat.succ_pos n)
  have hS : 1≤S := Nat.mul_pos hn hq
  have hH : 1≤H := (by decide : 1≤16).trans (CandidateSize.scale_ge_sixteen S)
  have hW : 1≤W := Nat.one_le_pow _ _ hH
  have hB : H^5≤N := by
    change H^5≤O n q D W+frameCount n+_
    rw [show frameCount n=H^5 by unfold frameCount frames; rfl]
    omega
  have hO : S*W+D+S*W≤N := by change O n q D W≤O n q D W+frameCount n+_; omega
  have hWN : W≤N := (Nat.pow_le_pow_right (by omega : 0<H) (by omega : 4≤5)).trans hB
  have hHN : H≤N := (show H≤H^5 by simpa using Nat.pow_le_pow_right (by omega : 0<H) (by omega : 1≤5)).trans hB
  have hSN : S≤N := (Nat.le_mul_of_pos_right _ hW).trans (by omega : S*W≤N)
  have hnN : n≤N := (Nat.le_mul_of_pos_right _ hq).trans hSN
  have hqN : q≤N := (Nat.le_mul_of_pos_left _ hn).trans hSN
  change 1≤N ∧ n≤N ∧ q≤N ∧ S≤N ∧ H≤N ∧ W≤N ∧ D≤N ∧ H^5≤N ∧ S*W+D+S*W≤N
  exact ⟨by omega,hnN,hqN,hSN,hHN,hWN,by omega,hB,hO⟩

def sourceEnvelope (L : ℕ) : ℕ := 3*(2^4270*(L+1)^28)^5

theorem sourceEnvelope_ge (L : ℕ) : L≤sourceEnvelope L := by
  have hpow : L+1≤(L+1)^28 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos L) (by decide : 1≤28)
  have hc := Nat.one_le_pow 4270 2 (by decide)
  have hmul : (L+1)^28≤2^4270*(L+1)^28 := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((L+1)^28) hc
  have hbase : L+1≤2^4270*(L+1)^28 := hpow.trans hmul
  have hfive : 2^4270*(L+1)^28≤(2^4270*(L+1)^28)^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right ((Nat.succ_pos L).trans_le hbase) (by decide : 1≤5)
  exact (Nat.le_succ L).trans (hbase.trans (hfive.trans (Nat.le_mul_of_pos_left _ (by decide : 0<(3:ℕ)))))

theorem actual_size_envelope (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n))
    (hconvex : ∀m,ConvexOptimum m (knownZ m)) (L : ℕ) (hnL : n≤L) :
    size n hn pi≤sourceEnvelope L := by
  have h := (deterministic_reduction n hn pi 0 hconvex).1
  exact h.trans (by unfold sourceEnvelope; gcongr)

#print axioms all_parameters
#print axioms sourceEnvelope_ge
#print axioms actual_size_envelope
end Q4.Candidate.ConstructionParameterBounds
