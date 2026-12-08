module
public import DistinctCycleLengths.V2K14GroupCharges
public import DistinctCycleLengths.V2K14MovingWordSound
public import DistinctCycleLengths.V2K14MovingHistogram

/-! A single certified row bounds the physical density by its integer units.
The inequality uses the same denominator and upward rounding as the archive. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram
open V2K14Fixed V2MaskGraph V2XorCatalogue

def mass (r : PackedRow) : ℚ := (r.massNum:ℚ)/r.massDen

private theorem ceil_mul (a d : ℕ) (hd : 0<d) :
    a ≤ (a+d-1)/d*d := by
  have modlt := Nat.mod_lt (a+d-1) hd
  have eq := Nat.mod_add_div (a+d-1) d
  rw [Nat.mul_comm d] at eq
  omega

private theorem exact_le_units (r : PackedRow) (g : SlotGroup) (den : 0<r.massDen)
    (order : g.ends.1 < g.ends.2) :
    (scale:ℚ)*g.copies*mass r / (stepQ*|(g.ends.2:ℚ)-g.ends.1|) ≤ (roundedUnits r g:ℚ) := by
  let a := 10^23*16000000*r.massNum*g.copies
  let d := r.massDen*33323*(g.ends.2-g.ends.1)
  have hd : 0<d := by dsimp [d]; exact Nat.mul_pos (Nat.mul_pos den (by decide)) (Nat.sub_pos_of_lt order)
  have b := ceil_mul a d hd
  change a ≤ roundedUnits r g * d at b
  have rational : (a:ℚ) ≤ (roundedUnits r g:ℚ) * (d:ℚ) := by exact_mod_cast b
  have gap : (0:ℚ) < g.ends.2 - g.ends.1 := sub_pos.mpr (by exact_mod_cast order)
  have massPos : (0:ℚ)<r.massDen := by exact_mod_cast den
  rw [abs_of_pos gap]
  apply (div_le_iff₀ (mul_pos (by norm_num [stepQ]) gap)).mpr
  unfold mass stepQ scale
  dsimp [a,d] at rational
  push_cast [Nat.cast_sub order.le] at rational
  field_simp [massPos.ne']
  norm_num at *
  nlinarith only [rational]

private theorem billed_le (r : PackedRow) (g : SlotGroup) (den : 0<r.massDen)
    (order : g.ends.1 < g.ends.2) (i : ℕ) :
    (g.billed (mass r)).live i ≤ (groupLoad r g i:ℤ) := by
  have cond : activeSlot g.ends i ↔ g.ends.1 ≤ i ∧ i < g.ends.2 := by
    simp [activeSlot,min_eq_left order.le,max_eq_right order.le]
  change (if activeSlot g.ends i then ⌈(scale:ℚ)*g.copies*mass r /
      (stepQ*|(g.ends.2:ℚ)-g.ends.1|)⌉ else (0:ℤ)) ≤
        ((if g.ends.1 ≤ i ∧ i < g.ends.2 then roundedUnits r g else 0 : ℕ):ℤ)
  by_cases yes : activeSlot g.ends i
  · rw [ite_eq_left yes,ite_eq_left (cond.mp yes)]
    apply Int.ceil_le.mpr
    rw [Int.cast_natCast]
    exact exact_le_units r g den order
  · have ord : ¬ (g.ends.1 ≤ i ∧ i < g.ends.2) := fun h => yes (cond.mpr h)
    rw [ite_eq_right yes,ite_eq_right ord]
    decide

private theorem sum_bill_le (r : PackedRow) (gs : List SlotGroup) (den : 0<r.massDen)
    (order : ∀ g∈gs,g.ends.1<g.ends.2) (i : ℕ) :
    ((gs.map (fun g => (g.billed (mass r)).live i)).sum:ℤ) ≤
      ((gs.map (fun g => groupLoad r g i)).sum:ℕ) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (billed_le r g den (order _ List.mem_cons_self) i)
      (ih fun g hg => order _ (List.mem_cons_of_mem _ hg))

theorem physical_row_le (r : PackedRow) (xs : List (ℕ × ℕ)) (w : ℚ)
    (weights : w = mass r) (profile : grouped xs r.groups) (good : admissibleRow 15365 r) (i : ℕ) :
    (scale:ℚ) * (xs.map (fun ab => slotHeight w ab i)).sum ≤ (rowLoad r i:ℚ) := by
  subst w
  have h := histogram_bound [⟨mass r,xs,r.groups⟩] (by
    intro x hx; simp only [List.mem_singleton] at hx; subst x; exact profile) i
  have ok : 0<r.massDen ∧ ∀g∈r.groups,g.ends.1<g.ends.2 ∧ g.ends.2≤15365 := by
    simpa [admissibleRow] using good
  have b := sum_bill_le r r.groups ok.1 (fun g hg => (ok.2 _ hg).1) i
  have real := (Int.cast_le (R:=ℚ)).mpr b
  rw [Int.cast_natCast] at real
  apply le_trans _ real
  simpa [RowHistogram.exactHeight,RowHistogram.bills,Function.comp_def] using h

def affineEnds (p : RowMasks) := p.2.map (fun w => toSlots p.1 (endpointPair p.1 w))
def tetraEnds (r : Tetra.Row) := List.ofFn (fun k : Fin 7 => (r.lo[k],r.hi[k]))

theorem affine_row_bound (p : RowMasks) (good : admissibleRow 15365 (rawLookup p.1.sourceIndex))
    (weights : rowMass p.1 = mass (rawLookup p.1.sourceIndex))
    (counts : grouped (affineEnds p) (lookup p.1.sourceIndex)) (i : ℕ) :
    (scale:ℚ)*affineHeight p.1 p.2 i ≤ (rowLoad (rawLookup p.1.sourceIndex) i:ℚ) := by
  simpa [affineHeight,affineEnds,maskHeight,Function.comp_def] using
    physical_row_le _ _ _ weights counts good i

theorem tetra_row_bound (r : Tetra.Row) (good : admissibleRow 15365 (rawLookup r.sourceIndex))
    (weights : r.mass = mass (rawLookup r.sourceIndex))
    (counts : grouped (tetraEnds r) (lookup r.sourceIndex)) (i : ℕ) :
    (scale:ℚ)*tetraRowHeight r i ≤ (rowLoad (rawLookup r.sourceIndex) i:ℚ) := by
  unfold tetraRowHeight
  rw [← Fin.sum_ofFn]
  simpa [tetraEnds,List.map_ofFn,Function.comp_def] using physical_row_le _ _ _ weights counts good i

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
