module
public import DistinctCycleLengths.V2KernelWalsh
public import DistinctCycleLengths.V2KernelFiniteReserve

/-! A finite record carries an integer weight and a physical cycle mask.
The dyadic scale, integer character transform and floor of each entropy
contribution are evaluated before forming the single rational score. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
open Finset Mesh Mesh.EarCount V2CutCatalogue V2XorCatalogue
set_option backward.isDefEq.respectTransparency false

def heightScale : ℕ := 1000000

def shift (d w : ℕ) : ℕ := (d/w).log2
def value (d w : ℕ) : ℚ := w/(d:ℚ)

def massOK (d : ℕ) (r : ℕ × ℕ) : Bool :=
  0<r.2 && 2*r.2≤d && 2^(shift d r.2)*r.2≤d

def floorScore (d : ℕ) (p : ℕ × ℕ) : ℤ :=
  ⌊(heightScale:ℚ)*finiteEntropyLower (value d p.2) (shift d p.2)⌋

def scoreOK (m n d : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  let rank : ℤ := (m:ℤ)-n+1
  (12000*rank+1097*(rank-2))*heightScale≤6000*(rows.map (floorScore d)).sum

theorem list_sum {A B : Type} [AddCommMonoid B] (xs : List A) (f : A → B) :
    (xs.map f).sum=∑ i : Fin xs.length,f xs[i] := by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f).symm

theorem floorScore_sound (m n d : ℕ) (rows : List (ℕ × ℕ)) (budget : scoreOK m n d rows) :
    2*((m:ℚ)-n+1)+((m:ℚ)-n-1)*(1097/6000)≤
      ∑ i : Fin rows.length,finiteEntropyLower (value d rows[i].2) (shift d rows[i].2) := by
  unfold scoreOK at budget
  simp only [decide_eq_true_eq] at budget
  rw [list_sum] at budget
  have q := (Int.cast_le (R:=ℚ)).mpr budget
  push_cast at q
  have each (i : Fin rows.length) : (floorScore d rows[i]:ℚ) ≤
      (heightScale:ℚ)*finiteEntropyLower (value d rows[i].2) (shift d rows[i].2) := Int.floor_le _
  have total := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [←mul_sum] at total
  norm_num only [heightScale,Nat.cast_ofNat] at q total
  linarith only [q,total]

theorem finite_rows_reserve {m n : ℕ} (G : Edges m n) (d : ℕ) (rows : List (ℕ × ℕ))
    (hd : 0<d) (valid : ∀ i : Fin rows.length,Circuit G (decode m rows[i].1))
    (unique : Function.Injective (fun i : Fin rows.length => decode m rows[i].1))
    (mass : rows.all (massOK d))
    (unit : ∀ e : Fin m,(rows.map (fun p => if p.1.testBit e.val then p.2 else 0)).sum=d)
    (chords : List (Fin m)) (nd : chords.Nodup) (side : Fin m → Finset (Fin n))
    (cuts : isolates G chords.toFinsetᶜ side) (fs : List (Fin m × ℕ))
    (basis : ∀ p∈fs,EvenEdges G (decode m p.2) ∧ decode m p.2 \ chords.toFinsetᶜ={p.1})
    (cover : ∀ e∈chords,e∈fs.map Prod.fst) (test : Walsh.good chords d rows)
    (score : scoreOK m n d rows) : HasReserve G 0 := by
  have hq : 0<(d:ℚ) := by exact_mod_cast hd
  have localOK (i : Fin rows.length) := List.all_eq_true.mp mass rows[i] (by simp)
  simp only [massOK,Bool.and_eq_true,decide_eq_true_eq] at localOK
  apply finite_cotree_reserve G _ valid unique (fun i => value d rows[i].2) (fun i => shift d rows[i].2)
    _ _ _ chords.toFinsetᶜ side cuts fs basis _ _ (floorScore_sound m n d rows score)
  · intro i
    refine ⟨div_pos (by exact_mod_cast (localOK i).1.1) hq,?_⟩
    apply (div_le_iff₀ hq).mpr
    have q := (Nat.cast_le (α:=ℚ)).mpr (localOK i).1.2
    push_cast at q
    linarith only [q]
  · intro i
    unfold value
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hq).mpr
    rw [one_mul]
    exact_mod_cast (localOK i).2
  · intro e
    have all := congrArg (fun n : ℕ => (n:ℚ)/d) (unit e)
    rw [list_sum] at all
    simp only [Nat.cast_sum,apply_ite,Nat.cast_zero,div_self hq.ne'] at all
    rw [Finset.sum_div] at all
    apply Eq.trans _ all
    apply sum_congr rfl
    intro i _
    simp only [decode,mem_filter,mem_univ,true_and,value,ite_div,zero_div]
  · simpa using cover
  · intro A sub ne
    have check := Walsh.good_cotree_load chords nd d rows test A (by simpa using sub) ne
    rw [list_sum] at check
    have q := (Nat.cast_le (α:=ℚ)).mpr check
    simp only [Nat.cast_sum,apply_ite,Nat.cast_zero] at q
    apply (le_div_iff₀ hq).mpr (by simpa using q) |>.trans_eq
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    simp only [value,ite_div,zero_div,ite_not]
    split <;> split <;> first | rfl | contradiction

end DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
