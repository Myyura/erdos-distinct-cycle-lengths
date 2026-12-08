module
public import DistinctCycleLengths.V2KernelCotreeCharacters
public import DistinctCycleLengths.V2KernelReserveArithmetic

/-! Integer Walsh transform of the cotree weight distribution.
Inserting a cycle adds its weight with the sign of its physical
character at every transform coordinate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Walsh
open Finset Mesh Mesh.EarCount V2XorCatalogue
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}

theorem read_pair (f : ℤ → ℤ → ℤ) (a : ℕ) (xs : List (Fin m)) (l r : Cube xs.length) :
    read a xs (pair f l r)=f (read a xs l) (read a xs r) := by
  induction xs with
  | nil => cases l;cases r;rfl
  | cons e es ih =>
    cases l with | node l l' =>
      cases r with | node r r' =>
        cases h : a.testBit e.val <;> simp [read,pair,h,ih]

theorem read_checked (a : ℕ) (xs : List (Fin m)) (t : Cube xs.length) (bound : ℤ) (skip : Bool)
    (ok : check bound skip t) (nonzero : skip=false ∨ ∃ e∈xs,a.testBit e.val=true) :
    read a xs t ≤ bound := by
  induction xs generalizing skip with
  | nil =>
    cases t with | leaf v =>
      have eq : skip=false := nonzero.resolve_right (by simp)
      simpa [check,read,eq] using ok
  | cons e es ih =>
    cases t with | node l r =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      cases h : a.testBit e.val
      · simp only [read,h,Bool.false_eq_true,↓reduceIte]
        apply ih l skip left
        simpa [h] using nonzero
      · simpa [read,h] using ih r false right (Or.inl rfl)

def charSign (z : ZMod 2) : ℤ := if z=0 then 1 else -1

theorem sign_add (a b : ZMod 2) : charSign (a+b)=charSign a * charSign b := by decide +revert

def parity (a word : ℕ) : List (Fin m) → ZMod 2
  | [] => 0
  | e::es => (if a.testBit e.val && word.testBit e.val then 1 else 0)+parity a word es

theorem read_insert (a word : ℕ) (w : ℤ) (xs : List (Fin m)) (t : Cube xs.length) :
    read a xs (transform (insert word w xs t))=
      read a xs (transform t)+charSign (parity a word xs)*w := by
  induction xs with
  | nil => cases t;simp [read,insert,transform,parity,charSign]
  | cons e es ih =>
    cases t with | node l r =>
      cases b : a.testBit e.val <;> cases c : word.testBit e.val <;>
        simp [insert,b,c,transform,read,read_pair,ih,parity,sign_add,show charSign 1= -1 by decide] <;> ring

theorem read_zero (a : ℕ) (xs : List (Fin m)) : read a xs (transform (zeros xs.length))=0 := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases b : a.testBit e.val <;> simp [zeros,transform,read,read_pair,b,ih]

theorem read_data (a : ℕ) (xs : List (Fin m)) (rows : List (ℕ × ℕ)) :
    read a xs (transform (data xs rows)) =
    (rows.map (fun p => charSign (parity a p.1 xs)*(p.2:ℤ))).sum := by
  have all (rs : List (ℕ × ℕ)) (t : Cube xs.length) :
      read a xs (transform (rs.foldl (fun z p => insert p.1 (p.2:ℤ) xs z) t)) =
        read a xs (transform t)+(rs.map (fun p => charSign (parity a p.1 xs)*(p.2:ℤ))).sum := by
    induction rs generalizing t with
    | nil => simp
    | cons p ps ih => simp [ih,read_insert,add_assoc]
  simpa [data,read_zero] using all rows (zeros xs.length)

theorem odd_integer_load (xs : List (Fin m)) (den : ℕ) (rows : List (ℕ × ℕ)) (ok : good xs den rows)
    (a : ℕ) (hit : ∃ e∈xs,a.testBit e.val=true) :
    den ≤ (rows.map (fun p => if parity a p.1 xs≠0 then p.2 else 0)).sum := by
  have signed := read_checked a xs _ _ true ok (Or.inr hit)
  rw [read_data] at signed
  have eq : (rows.map (fun p => charSign (parity a p.1 xs)*(p.2:ℤ))).sum =
      (rows.map (fun p => (p.2:ℤ))).sum -
        2*((rows.map (fun p => if parity a p.1 xs≠0 then p.2 else 0)).sum:ℕ) := by
    clear signed ok
    induction rows with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
      by_cases h : parity a p.1 xs=0 <;> simp [h,charSign] <;> ring
  rw [eq] at signed
  omega

/-- A physical cotree subset has a bit mask on the original edge numbers. -/
private theorem represents (A : Finset (Fin m)) :
    ∃ a : ℕ,∀ e : Fin m,a.testBit e.val=true ↔ e∈A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert e S _ ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨(2^e.val) ||| b,?_⟩
    intro f
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,h,mem_insert]
    simp [Fin.ext_iff,eq_comm]

private theorem parity_eq (xs : List (Fin m)) (nd : xs.Nodup) (a word : ℕ) (A : Finset (Fin m))
    (bits : ∀ e : Fin m,a.testBit e.val=true ↔ e∈A) :
    parity a word xs = ∑ e ∈ xs.toFinset,if e∈A then chi (decode m word) e else 0 := by
  induction xs with
  | nil => simp [parity]
  | cons e es ih =>
    obtain ⟨off,distinct⟩ := List.nodup_cons.mp nd
    rw [parity,List.toFinset_cons,sum_insert (by simpa using off),ih distinct]
    congr 1
    have hit := bits e
    cases b : a.testBit e.val <;> cases c : word.testBit e.val <;> simp_all [chi,decode]

/-- One polynomial-time integer transform validates the odd loads on
all cotree subsets at once. The masks refer to physical edges. -/
theorem good_cotree_load (xs : List (Fin m)) (nd : xs.Nodup) (den : ℕ)
    (rows : List (ℕ × ℕ)) (ok : good xs den rows) (A : Finset (Fin m))
    (sub : A⊆xs.toFinset) (ne : A.Nonempty) :
    den≤(rows.map (fun p => if chordParity A (decode m p.1)≠0 then p.2 else 0)).sum := by
  obtain ⟨a,bits⟩ := represents A
  obtain ⟨e,he⟩ := ne
  have test := odd_integer_load xs den rows ok a ⟨e,List.mem_toFinset.mp (sub he),(bits e).mpr he⟩
  have eq (word : ℕ) : parity a word xs=chordParity A (decode m word) := by
    rw [parity_eq xs nd a word A bits,←sum_filter,show xs.toFinset.filter (· ∈ A) = A by ext e;simp;exact fun h => List.mem_toFinset.mp (sub h)]
    rfl
  simpa only [eq] using test

end DistinctCycleLengths.V2.TwoState.Hull.Walsh
