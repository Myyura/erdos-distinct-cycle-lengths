module
public import DistinctCycleLengths.V2FixedBitSums
public import DistinctCycleLengths.V2MaskSums

/-! A labelled edge contributes both endpoints of the same affine
segment. Storing the two sums in separate radix fields is lossless
when the total of the first coordinates is smaller than the radix. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open Finset V2MaskGraph V2XorCatalogue

def radix (base : Nat) (p : Nat × Nat) := p.1+base*p.2

def terms (base : Nat) (ws : List (Nat × Nat)) (cols : Nat → Nat) :=
  List.ofFn fun e : Fin ws.length => (cols e.val,radix base ws[e.val])

theorem read_terms (base width j w : Nat) (ws : List (Nat × Nat)) (cols : Nat→Nat)
    (valid : ∀ p∈ws,radix base p<2^width)
    (bits : ∀e<ws.length,(cols e).testBit j=w.testBit e) :
    readColumns j (weighted width (terms base ws cols)) =
      radix base (maskSum Prod.fst ws w,maskSum Prod.snd ws w) := by
  rw [read_weighted]
  · rw [terms,List.map_ofFn,Fin.sum_ofFn,radix,maskSum_eq,maskSum_eq]
    unfold decode
    rw [sum_filter,sum_filter,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [Function.comp_apply,bits e.val e.isLt]
    cases w.testBit e.val <;> simp [radix]
  · intro p hp
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hp
    exact valid _ (List.getElem_mem e.isLt)

theorem component_le (f : Nat × Nat → Nat) (ws : List (Nat × Nat)) (w : Nat) :
    maskSum f ws w ≤ (ws.map f).sum := by
  induction ws generalizing w with
  | nil => simp [maskSum]
  | cons p ps ih =>
    simp only [maskSum,List.map_cons,List.sum_cons]
    have := ih (w >>> 1)
    split <;> omega

theorem radix_inj {base : Nat} {a b : Nat × Nat} (ha : a.1<base) (hb : b.1<base) :
    radix base a=radix base b ↔ a=b := by
  constructor
  · intro h
    have h1 : a.1=b.1 := by
      simpa [radix,Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg (· % base) h
    apply Prod.ext h1
    have p : 0<base := Nat.zero_lt_of_lt ha
    unfold radix at h
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel h)
  · rintro rfl; rfl

end DistinctCycleLengths.FixedBitSlice
