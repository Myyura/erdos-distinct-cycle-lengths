module
public import DistinctCycleLengths.V2K14MovingCellDensity
public import Std.Data.TreeMap.Lemmas

/-! Compare a list of upward-rounded moving bands with the original
register by adding one integer at each entrance and subtracting it at
each exit. The register is scanned once after the events are indexed. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open Finset

structure BilledBand where
  endpoints : ℕ × ℕ
  units : ℤ
deriving DecidableEq

namespace BilledBand

def left (b : BilledBand) := min b.endpoints.1 b.endpoints.2
def right (b : BilledBand) := max b.endpoints.1 b.endpoints.2
def live (b : BilledBand) (i : ℕ) : ℤ := if activeSlot b.endpoints i then b.units else 0
def event (b : BilledBand) (i : ℕ) : ℤ :=
  (if i=b.left then b.units else 0) - (if i=b.right then b.units else 0)

private theorem sum_events (b : BilledBand) (i : ℕ) :
    ∑ j ∈ range (i+1), b.event j = b.live i := by
  simp only [event,sum_sub_distrib]
  rw [sum_ite_eq' _ b.left (fun _ => b.units),sum_ite_eq' _ b.right (fun _ => b.units)]
  simp only [mem_range,live,activeSlot,left,right]
  have le := min_le_max (a:=b.endpoints.1) (b:=b.endpoints.2)
  split_ifs <;> omega

end BilledBand

abbrev EventIndex := Std.TreeMap ℕ ℤ

def addEvent (idx : EventIndex) (k : ℕ) (d : ℤ) :=
  idx.insert k (idx.getD k 0 + d)

private theorem lookup_addEvent (idx : EventIndex) (k : ℕ) (d : ℤ) (j : ℕ) :
    (addEvent idx k d).getD j 0 = idx.getD j 0 + if j=k then d else 0 := by
  rw [addEvent,Std.TreeMap.getD_insert]
  by_cases e : j=k
  · subst j; simp
  · simp [e,Ne.symm e]

def recordBand (idx : EventIndex) (b : BilledBand) :=
  addEvent (addEvent idx b.left b.units) b.right (-b.units)

def eventIndex (bs : List BilledBand) : EventIndex := bs.foldl recordBand ∅

private theorem lookup_fold (bs : List BilledBand) (idx : EventIndex) (j : ℕ) :
    (bs.foldl recordBand idx).getD j 0 = idx.getD j 0 + (bs.map (fun b => b.event j)).sum := by
  induction bs generalizing idx with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,ih,recordBand,lookup_addEvent,lookup_addEvent]
    simp only [List.map_cons,List.sum_cons,BilledBand.event]
    split_ifs <;> omega

theorem events_realize (bs : List BilledBand) (i : ℕ) :
    (bs.map (fun b => b.live i)).sum = ∑ j ∈ range (i+1), (eventIndex bs).getD j 0 := by
  have empty (j : ℕ) : (∅ : EventIndex).getD j 0 = 0 := rfl
  simp only [eventIndex,lookup_fold,empty,zero_add]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,BilledBand.sum_events,ih]

/-- Check all transition cells, including cells with no endpoint events.
Events at the far right lie after the last measured interval. -/
def checkEvents (idx : EventIndex) : ℕ → List (ℤ × ℤ) → Bool
  | _,[] => true
  | k, (d,_)::cs => decide (idx.getD k 0 = d) && checkEvents idx (k+1) cs

private theorem register_prefix (idx : EventIndex) (cs : List (ℤ × ℤ)) (k : ℕ)
    (agree : checkEvents idx k cs) (i : ℕ) (hi : i<cs.length) (x : ℤ) :
    (layerEntries x cs i).2 = x + ∑ j ∈ range (i+1), idx.getD (k+j) 0 := by
  induction cs generalizing x k i with
  | nil => simp at hi
  | cons p cs ih =>
    obtain ⟨d,c⟩ := p
    simp only [checkEvents,Bool.and_eq_true,decide_eq_true_eq] at agree
    cases i with
    | zero => simp [layerEntries,agree.1]
    | succ i =>
      change (layerEntries (x+d) cs i).2 = _
      have bound : i<cs.length := by simpa using hi
      rw [ih (k+1) agree.2 i bound (x+d),sum_range_succ' (fun j => idx.getD (k+j) 0) (i+1)]
      simp only [Nat.add_zero,← agree.1]
      have add (j : ℕ) : k+1+j=k+(j+1) := by omega
      simp only [add]
      abel

theorem billed_register (bs : List BilledBand) (checks : checkEvents (eventIndex bs) 0 cells)
    (i : CellIndex) :
    (bs.map (fun b => b.live i.val)).sum = (layerEntries 0 cells i.val).2 := by
  have h : i.val < cells.length := by rw [cell_count]; exact i.isLt
  rw [events_realize,register_prefix _ _ 0 checks i.val h 0]
  simp

/-- Splitting the raw cells into the repository's 256-cell shards does
not change the computed event check. -/
theorem checkEvents_append (idx : EventIndex) (k : ℕ) (xs ys : List (ℤ × ℤ)) :
    checkEvents idx k (xs++ys) = (checkEvents idx k xs && checkEvents idx (k+xs.length) ys) := by
  induction xs generalizing k with
  | nil => simp [checkEvents]
  | cons p xs ih =>
    obtain ⟨d,c⟩ := p
    simp [checkEvents,ih,Bool.and_assoc,Nat.add_comm,Nat.add_left_comm]

end DistinctCycleLengths.V2K14.Ledger
