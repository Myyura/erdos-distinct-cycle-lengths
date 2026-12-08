module
public import DistinctCycleLengths.V2K14FixedBandTrace
public import Mathlib.Data.Nat.Find

/-! Match active endpoint groups to the unique local trace interval
containing a given global knot index. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open Finset

def Trace.localActive (a : Trace) (i j : Nat) :=
  (a.cut (a.band i).lo).location ≤ j ∧ j < (a.cut (a.band i).hi).location

instance (a : Trace) (i j : Nat) : Decidable (a.localActive i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Trace.globalUnits (a : Trace) (j : Nat) : Nat :=
  ∑ i : Fin a.bands, if a.localActive i.val j then (a.band i.val).units else 0

theorem Trace.monotone (a : Trace) (raw : Sweep) (v : a.Valid raw) {i j : Nat} (le : i≤j) (hi : j<a.cuts) :
    (a.cut i).location ≤ (a.cut j).location := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have check := v.cuts k (by omega)
    simp only [Trace.cutOK,decide_eq_true_eq] at check
    exact (ih (by omega)).trans (check.2 hi).1.le

private theorem local_segment (a : Trace) (raw : Sweep) (v : a.Valid raw) (j : Nat)
    (yes : ∃ i : Fin a.bands,a.localActive i.val j) :
    ∃ k, k+1<a.cuts ∧ (a.cut k).location≤j ∧ j<(a.cut (k+1)).location := by
  classical
  obtain ⟨i,l,h⟩ := yes
  have band := v.bands i.val i.isLt
  simp only [Trace.bandOK,decide_eq_true_eq] at band
  have both := band.2.1.trans band.2.2.1
  have existsAbove : ∃ k,k<a.cuts ∧ j<(a.cut k).location := ⟨_,band.2.2.1,h⟩
  let k := Nat.find existsAbove
  have hk : k<a.cuts ∧ j<(a.cut k).location := Nat.find_spec existsAbove
  have kn : k≠0 := by
    intro eq; rw [eq] at hk
    exact (not_lt_of_ge ((a.monotone raw v (Nat.zero_le _) both).trans l)) hk.2
  have step : k-1+1=k := by omega
  refine ⟨k-1,step ▸ hk.1,?_,step ▸ hk.2⟩
  by_contra! larger
  exact Nat.find_min existsAbove (show k-1<k by omega) ⟨by omega,larger⟩

private theorem live_at (a : Trace) (raw : Sweep) (v : a.Valid raw)
    (j k : Nat) (hk : k+1<a.cuts) (left : (a.cut k).location≤j) (right : j<(a.cut (k+1)).location)
    (i : Fin a.bands) : a.localActive i.val j ↔ (a.band i.val).lo ≤ k ∧ k < (a.band i.val).hi := by
  have ok := v.bands i.val i.isLt
  simp only [Trace.bandOK,decide_eq_true_eq] at ok
  obtain ⟨_,ord,last,_⟩ := ok
  constructor
  · rintro ⟨l,r⟩
    constructor
    · by_contra! wrong
      exact (not_lt_of_ge ((a.monotone raw v wrong (ord.trans last)).trans l)) right
    · by_contra! wrong
      exact (not_lt_of_ge ((a.monotone raw v wrong (by omega)).trans left)) r
  · rintro ⟨l,r⟩
    exact ⟨(a.monotone raw v l (by omega)).trans left,right.trans_le (a.monotone raw v r last)⟩

private theorem units_at (a : Trace) (raw : Sweep) (v : a.Valid raw)
    (j k : Nat) (hk : k+1<a.cuts) (left : (a.cut k).location≤j) (right : j<(a.cut (k+1)).location) :
    a.globalUnits j = (a.cut k).units := by
  let fst : Coeff →+ ℤ := AddMonoidHom.fst _ _
  have h := congrArg fst (a.jumps.native_total v.jumps k (by change k<a.cuts; omega))
  rw [map_sum] at h
  have eq (i : Fin a.bands) : fst (a.jumps.activeCoeff i.val k) =
      ((if a.localActive i.val j then (a.band i.val).units else 0 : Nat) : Int) := by
    change (if (a.band i.val).lo≤k ∧ k<(a.band i.val).hi then (((a.band i.val).units:ℤ),0,0) else (0:Coeff)).1 = _
    by_cases yes : a.localActive i.val j
    · rw [ite_eq_left yes,ite_eq_left ((live_at a raw v j k hk left right i).mp yes)]
    · rw [ite_eq_right yes,ite_eq_right (fun h => yes ((live_at a raw v j k hk left right i).mpr h))]; rfl
  change (∑ i : Fin a.bands,fst (a.jumps.activeCoeff i.val k)) = ((a.cut k).units : Int) at h
  simp_rw [eq] at h
  exact_mod_cast h

theorem profile_slot (a : Trace) (raw : Sweep) (v : a.Valid raw) (j : Nat) :
    a.globalUnits j = 0 ∨ ∃ i : Fin raw.count,
    (raw.source i.val).row=a.id ∧ (raw.source i.val).lo≤j ∧ j<(raw.source i.val).hi ∧
    (raw.source i.val).coeff.2=(0,0) ∧
    (a.massNum*a.edgeDen*a.globalUnits j*10^22 : Nat) ≤ (raw.source i.val).coeff.1 * (a.massDen*a.multiple:Nat) := by
  by_cases any : ∃ i : Fin a.bands,a.localActive i.val j
  · obtain ⟨k,limit,left,right⟩ := local_segment a raw v j any
    rw [units_at a raw v j k limit left right]
    have rawRow := v.cuts k (by omega)
    simp only [Trace.cutOK,decide_eq_true_eq] at rawRow
    obtain z|⟨index,id,low,high,poly,pay⟩ := (rawRow.2 limit).2
    · exact Or.inl z
    · exact Or.inr ⟨⟨_,index⟩,id,low.trans left,right.trans_le high,poly,pay⟩
  · left
    have no (i : Fin a.bands) : ¬a.localActive i.val j := fun hi => any ⟨i,hi⟩
    simp [Trace.globalUnits,no]

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
