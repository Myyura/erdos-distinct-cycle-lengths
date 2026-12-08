module
public import DistinctCycleLengths.V2K14MovingWord
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-! The digits of the occupation integer are individual cell charges. The
total-unit bound rules out carries, so this encoding is injective on all cells. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram
open Finset

private theorem brad : 1 < radix := by decide

def polynomial (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * radix^i

def digit (w i : ℕ) := (w / radix^i) % radix

private theorem polynomial_succ (n : ℕ) (f : ℕ → ℕ) :
    polynomial (n+1) f = f 0 + radix * polynomial n (fun i => f (i+1)) := by
  rw [polynomial,sum_range_succ',polynomial,mul_sum]
  simp only [pow_zero,mul_one,pow_succ]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem digit_polynomial {n i : ℕ} (f : ℕ → ℕ) (hi : i<n)
    (bounded : ∀ k<n, f k < radix) : digit (polynomial n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have small : f 0 < radix := bounded 0 (by omega)
    rw [polynomial_succ]
    cases i with
    | zero => simp [digit,Nat.mod_eq_of_lt small]
    | succ i =>
      have div : (f 0 + radix * polynomial n (fun j => f (j+1)))/radix =
          polynomial n (fun j => f (j+1)) := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0<radix), Nat.div_eq_of_lt small,zero_add]
      change ((f 0 + radix * _) / radix^(i+1)) % radix = _
      rw [pow_succ',← Nat.div_div_eq_div_mul,div]
      exact ih (fun j => f (j+1)) (by omega) (fun j hj => bounded _ (by omega))

def groupLoad (r : PackedRow) (g : SlotGroup) (i : ℕ) :=
  if g.ends.1 ≤ i ∧ i < g.ends.2 then roundedUnits r g else 0

private theorem endpoint_polynomial (r : PackedRow) (g : SlotGroup) (n : ℕ)
    (le : g.ends.1 ≤ g.ends.2) (bound : g.ends.2 ≤ n) :
    endpointWord (roundedUnits r g) g.ends.1 g.ends.2 = (radix-1)*polynomial n (groupLoad r g) := by
  obtain ⟨⟨lo,hi⟩,c⟩ := g
  change lo ≤ hi at le
  change hi ≤ n at bound
  let u := roundedUnits r ⟨(lo,hi),c⟩
  change endpointWord u lo hi = (radix-1) * ∑ i ∈ range n, (if lo ≤ i ∧ i<hi then u else 0) * radix^i
  have filterEq : (range n).filter (fun i => lo ≤ i ∧ i<hi) = Ico lo hi := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]; omega
  simp only [ite_mul,zero_mul,← sum_filter,filterEq,← mul_sum]
  have shifted (i : ℕ) : u <<< (digitBits*i) = u*radix^i := by rw [Nat.shiftLeft_eq,radix,pow_mul]
  rw [endpointWord,shifted,shifted,← Nat.mul_sub]
  apply_fun (fun z : ℕ => (z:ℤ)) using Nat.cast_injective
  have powle : radix^lo ≤ radix^hi := Nat.pow_le_pow_right brad.le le
  push_cast [Nat.cast_sub powle,Nat.cast_sub brad.le]
  have geom := geom_sum_Ico_mul (radix:ℤ) le
  push_cast at *
  rw [← geom]
  ring

private theorem pair_fold (xs : List (ℕ × ℕ)) (a : ℕ × ℕ) :
    xs.foldl (fun a b => (a.1+b.1,a.2+b.2)) a =
      (a.1+(xs.map Prod.fst).sum, a.2+(xs.map Prod.snd).sum) := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih => simp [ih,Nat.add_assoc]

theorem sumWords_eq (xs : List (ℕ × ℕ)) :
    sumWords xs = ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum) := by
  simp [sumWords,pair_fold]

theorem blockWord_append (rs ss : List PackedRow) :
    blockWord (rs++ss) =
      ((blockWord rs).1+(blockWord ss).1,(blockWord rs).2+(blockWord ss).2) := by
  simp [blockWord,sumWords_eq]

theorem sumWords_append (xs ys : List (ℕ × ℕ)) :
    sumWords (xs++ys) = ((sumWords xs).1+(sumWords ys).1,(sumWords xs).2+(sumWords ys).2) := by
  simp [sumWords_eq]

private theorem sumWords_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    sumWords (p::ps) = (p.1+(sumWords ps).1,p.2+(sumWords ps).2) := by simp [sumWords_eq]

private theorem packetSum_append (ps qs : List Packet) :
    packetSum (ps++qs) = ((packetSum ps).1+(packetSum qs).1,(packetSum ps).2+(packetSum qs).2) := by
  simp only [packetSum,List.map_append,sumWords_append]

theorem packetSum_flatten (blocks : List (List Packet)) :
    packetSum blocks.flatten = sumWords (blocks.map packetSum) := by
  induction blocks with
  | nil => rfl
  | cons p ps ih => rw [List.flatten_cons,packetSum_append,List.map_cons,sumWords_cons,ih]

private theorem row_packets (r : PackedRow) :
    packetSum (packets [r]) = rowWord r := by
  obtain ⟨m,d,cs⟩ := r
  simp only [rowWord,packets,List.flatMap_cons,List.flatMap_nil,List.append_nil,PackedRow.groups]
  induction cs with
  | nil => rfl
  | cons w cs ih =>
    simp only [List.map_cons,packetSum] at ih ⊢
    simp only [List.map_map,List.flatMap_cons,List.map_append,sumWords_append] at ⊢
    change sumWords ([packetWord (m,d,w)] ++ _) = _
    rw [sumWords_append]
    simp only [sumWords_eq,List.map_singleton,List.sum_singleton]
    simpa only [packetWord,groupWord,roundedUnits,sumWords_eq,List.map_map,Function.comp_def] using
      congrArg (fun z : ℕ × ℕ => ((packetWord (m,d,w)).1 + z.1,(packetWord (m,d,w)).2 + z.2)) ih

theorem block_as_packets (rs : List PackedRow) : blockWord rs = packetSum (packets rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have P (xs ys : List PackedRow) : packets (xs++ys) = packets xs ++ packets ys := by
      simp [packets]
    change blockWord ([r]++rs) = packetSum (packets ([r]++rs))
    rw [blockWord_append,P,packetSum_append,row_packets,ih]
    simp [blockWord,sumWords_eq]

def rowLoad (r : PackedRow) (i : ℕ) := (r.groups.map (fun g => groupLoad r g i)).sum
def blockLoad (rs : List PackedRow) (i : ℕ) := (rs.map (fun r => rowLoad r i)).sum

private theorem polynomial_add (n : ℕ) (f g : ℕ → ℕ) :
    polynomial n (fun i => f i + g i) = polynomial n f + polynomial n g := by
  simp [polynomial,add_mul,sum_add_distrib]

private theorem polynomial_list {A : Type} (xs : List A) (f : A → ℕ → ℕ) (n : ℕ) :
    polynomial n (fun i => (xs.map (fun a => f a i)).sum) = (xs.map (fun a => polynomial n (f a))).sum := by
  induction xs with
  | nil => simp [polynomial]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,polynomial_add,ih]

theorem block_polynomial (rs : List PackedRow) (n : ℕ) (good : rs.all (admissibleRow n)) :
    (blockWord rs).2 = (radix-1)*polynomial n (blockLoad rs) := by
  change _ = (radix-1)* polynomial n (fun i => (rs.map (fun r => rowLoad r i)).sum)
  simp only [blockWord,sumWords_eq,List.map_map,Function.comp_def,polynomial_list]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have ok := List.all_eq_true.mp good r hr
  simp only [admissibleRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  change (rowWord r).2 = (radix-1)*polynomial n (fun i => (r.groups.map (fun g => groupLoad r g i)).sum)
  simp only [rowWord,sumWords_eq,List.map_map,Function.comp_def,groupWord,polynomial_list]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left (fun g hg => endpoint_polynomial r g n (ok.2 g hg).1.le (ok.2 g hg).2)

private theorem sums_le {A : Type} (xs : List A) (f g : A → ℕ) (le : ∀ x∈xs,f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    apply Nat.add_le_add (le _ List.mem_cons_self)
    exact ih fun a ha => le a (List.mem_cons_of_mem _ ha)

theorem blockLoad_le (rs : List PackedRow) (i : ℕ) : blockLoad rs i ≤ (blockWord rs).1 := by
  simp only [blockWord,sumWords_eq,List.map_map,Function.comp_def,blockLoad]
  apply sums_le
  intro r _
  simp only [rowWord,sumWords_eq,List.map_map,Function.comp_def,groupWord,rowLoad]
  apply sums_le
  intro g _
  unfold groupLoad
  split <;> omega

theorem block_digit (rs : List PackedRow) {n : ℕ} (good : rs.all (admissibleRow n))
    (bound : (blockWord rs).1 < radix) (i : ℕ) (hi : i<n) :
    digit ((blockWord rs).2/(radix-1)) i = blockLoad rs i := by
  rw [block_polynomial rs n good,Nat.mul_div_cancel_left _ (by have := brad; omega)]
  exact digit_polynomial _ hi fun k _ => (blockLoad_le rs k).trans_lt bound

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
