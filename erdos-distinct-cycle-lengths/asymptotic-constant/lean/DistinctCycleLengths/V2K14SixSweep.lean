module
public import DistinctCycleLengths.V2K14Stripe0
public import DistinctCycleLengths.V2K14Stripe1
public import DistinctCycleLengths.V2K14Stripe2
public import DistinctCycleLengths.V2K14Stripe3

/-! The verified K14 six-edge bands respect unit capacity on each real length. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open Certificate

private theorem box_pass (k : ℕ) (hk : k < 34) : cellOk k = true := by
  interval_cases k
  · exact stripe00
  · exact stripe01
  · exact stripe02
  · exact stripe03
  · exact stripe04
  · exact stripe05
  · exact stripe06
  · exact stripe07
  · exact stripe08
  · exact stripe09
  · exact stripe10
  · exact stripe11
  · exact stripe12
  · exact stripe13
  · exact stripe14
  · exact stripe15
  · exact stripe16
  · exact stripe17
  · exact stripe18
  · exact stripe19
  · exact stripe20
  · exact stripe21
  · exact stripe22
  · exact stripe23
  · exact stripe24
  · exact stripe25
  · exact stripe26
  · exact stripe27
  · exact stripe28
  · exact stripe29
  · exact stripe30
  · exact stripe31
  · exact stripe32
  · exact stripe33

theorem height_le (x : ℕ) : height x (upperBands rows) ≤ budget := by
  rw [expand_bands]
  by_cases h : 880 ≤ x ∧ x < 1424
  · let k := (x-880)/16
    have hk : k < 34 := by dsimp [k]; omega
    apply checked_filtered_height 4 (880+16*k) checkedBands (box_pass k hk)
    · dsimp [k]; omega
    · dsimp [k]; omega
  · have off (b : Band) (hb : b ∈ checkedBands) : ¬b.active x := by
      have range : 880 ≤ b.lo ∧ b.hi ≤ 1424 := of_decide_eq_true (List.all_eq_true.mp extent b hb)
      unfold Band.active
      omega
    have z : (checkedBands.map (fun b => if b.active x then b.mass else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      simp [off b hb]
    exact z.le.trans (Nat.zero_le _)

end DistinctCycleLengths.V2K14
