module
public import DistinctCycleLengths.V2MaskColumns

/-! A column-wise subset check on a whole truth table. A proposed circuit
rejects every strict superset at once; the survivors must be exactly the
proposals. This is the antichain characterization of the actual cycles. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph.Columns
open V2XorCatalogue

abbrev Table := List (ℕ × ℕ)

def required (cap a : ℕ) : Table → ℕ
  | [] => cap
  | (e,c)::rest =>
    let t := required cap a rest
    if a.testBit e then c &&& t else t

def extra (a : ℕ) : Table → ℕ
  | [] => 0
  | (e,c)::rest =>
    let t := extra a rest
    if a.testBit e then t else c ||| t

def union (get : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => get x ||| union get xs

def strict (cap : ℕ) (tab : Table) (a : ℕ) := required cap a tab &&& extra a tab

def acceptance (cap : ℕ) (tab : Table) (ms : List ℕ) :=
  let nz := extra 0 tab
  nz ^^^ (nz &&& union (strict cap tab) ms)

def table {m} (fs : List (Fin m × ℕ)) : Table :=
  (List.range m).map (fun e => (e,column e fs))

theorem required_bit (a i cap : ℕ) (on : cap.testBit i = true) (xs : Table) :
    (required cap a xs).testBit i = true ↔ ∀ p ∈ xs, a.testBit p.1 = true → p.2.testBit i = true := by
  induction xs with
  | nil => simp [required,on]
  | cons p ps ih =>
    obtain ⟨e,c⟩ := p
    by_cases he : a.testBit e = true <;>
      simp [required,he,Nat.testBit_and,ih]

theorem extra_bit (a i : ℕ) (xs : Table) :
    (extra a xs).testBit i = true ↔ ∃ p ∈ xs, a.testBit p.1 = false ∧ p.2.testBit i = true := by
  induction xs with
  | nil => simp [extra]
  | cons p ps ih =>
    obtain ⟨e,c⟩ := p
    cases bit : a.testBit e <;> simp [extra,bit,Nat.testBit_or,ih]

theorem union_bit (f : ℕ → ℕ) (i : ℕ) (xs : List ℕ) :
    (union f xs).testBit i = true ↔ ∃ a ∈ xs, (f a).testBit i = true := by
  induction xs with
  | nil => simp [union]
  | cons _ _ ih => simp [union,Nat.testBit_or,ih]

private theorem bits_subset (a w : ℕ) (ha : a < 2^m) :
    (∀ i < m, a.testBit i = true → w.testBit i = true) ↔ contained a w := by
  rw [contained,← mask_subset_iff ha]
  constructor
  · intro h e he
    simpa [decode] using h e.val e.isLt (by simpa [decode] using he)
  · intro h i hi bit
    have hh : (⟨i,hi⟩ : Fin m) ∈ decode m a := by simpa [decode] using bit
    simpa [decode] using h hh

private theorem extras (fs : List (Fin m × ℕ)) (i) (hi : i < (span fs).length) (a : ℕ)
    (small : (span fs)[i] < 2^m) :
    (extra a (table fs)).testBit i = true ↔ ¬ contained (span fs)[i] a := by
  rw [extra_bit,← bits_subset _ _ small]
  simp only [table,List.mem_map,List.mem_range,not_forall]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,ha,hw⟩
    exact ⟨e,he,(column_bit e fs i hi) ▸ hw,by simpa using ha⟩
  · rintro ⟨e,he,hw,ha⟩
    exact ⟨(e,column e fs),⟨e,he,rfl⟩,Bool.eq_false_of_not_eq_true ha,(column_bit e fs i hi).symm ▸ hw⟩

theorem strict_bit (fs : List (Fin m × ℕ)) (a : ℕ) (ha : a < 2^m)
    (i) (hi : i < (span fs).length) (hb : (span fs)[i] < 2^m) :
    (strict (2^(span fs).length-1) (table fs) a).testBit i = true ↔
      contained a (span fs)[i] ∧ a ≠ (span fs)[i] := by
  simp only [strict,Nat.testBit_and,Bool.and_eq_true,
    required_bit a i (2^(span fs).length-1) (by simpa using hi) (table fs),extras fs i hi a hb]
  have req : (∀ p ∈ table fs, a.testBit p.1 = true → p.2.testBit i = true) ↔ contained a (span fs)[i] := by
    rw [← bits_subset _ _ ha]
    simp [table,column_bit _ fs i hi]
  rw [req]
  exact and_congr_right (fun sub => ⟨fun h eq => h (eq ▸ sub),fun h back => h (contained_antisymm sub back)⟩)

def eligible (ms : List ℕ) (w : ℕ) : Bool :=
  w != 0 && ms.all fun a => a == w || a &&& w != a

theorem acceptance_bit (fs : List (Fin m × ℕ)) (ms : List ℕ) (bound : ∀ a ∈ ms, a < 2^m)
    (i) (hi : i < (span fs).length) (hb : (span fs)[i] < 2^m) :
    (acceptance (2^(span fs).length-1) (table fs) ms).testBit i = eligible ms (span fs)[i] := by
  let w := (span fs)[i]
  have nz : (extra 0 (table fs)).testBit i = true ↔ w ≠ 0 := by
    rw [extras fs i hi 0 hb]
    simp [contained,w,eq_comm]
  have bad : (union (strict (2^(span fs).length-1) (table fs)) ms).testBit i = true ↔
      ∃ a ∈ ms, contained a w ∧ a ≠ w := by
    rw [union_bit]
    exact exists_congr (fun a => and_congr_right (fun h => strict_bit fs a (bound a h) i hi hb))
  apply Bool.eq_iff_iff.mpr
  change _ ↔ eligible ms w
  simp only [acceptance,Nat.testBit_xor,Nat.testBit_and,eligible,Bool.and_eq_true,bne_iff_ne,
    List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  have bits (b c : Bool) : (b ≠ (b && c)) ↔ b = true ∧ ¬c = true := by
    cases b <;> cases c <;> decide
  rw [bits,nz,bad]
  unfold contained
  grind

theorem select_mem {xs : List ℕ} (t w : ℕ) (h : w ∈ select xs t) : w ∈ xs := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    unfold select at h
    split at h
    · rcases List.mem_cons.mp h with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ tail)
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem table_suffices (a : Spectrum) (top : a.topologyOK) (tape : ℕ)
    (selected : a.masks = select (span a.generators) tape)
    (check : tape = acceptance (2^(span a.generators).length-1) (table a.generators) a.masks) :
    MaskList a.shape.graph a.masks := by
  simp only [Spectrum.topologyOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at top
  have bound := Spectrum.span_bound _ (fun p hp => (top.1.2 p hp).2)
  have inside : ∀ w ∈ a.masks, w ∈ span a.generators := fun w hw => select_mem _ _ (selected ▸ hw)
  have order : a.masks = (span a.generators).filter (eligible a.masks) := by
    refine selected.trans (select_eq _ _ _ ?_)
    intro i hi
    rw [check]
    exact acceptance_bit _ _ (fun w hw => bound w (inside w hw)) i hi (bound _ (List.getElem_mem ..))
  apply antichain_circuits _ _ _ top.1.1 _ (fun p hp => (top.1.2 p hp).1) top.2 bound _ inside
  intro w hw
  conv_lhs => rw [order]
  simp only [List.mem_filter,hw,true_and,eligible,Bool.and_eq_true,bne_iff_ne,
    List.all_eq_true,Bool.or_eq_true,beq_iff_eq,contained]
  grind

end DistinctCycleLengths.V2MaskGraph.Columns
