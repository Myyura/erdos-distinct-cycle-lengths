module
public import DistinctCycleLengths.V2MaskCircuits

/-! Gaussian elimination in the space of bit masks. To test whether a
nonzero even word is a circuit, set all of its absent edge coordinates to
zero. It is a circuit exactly when every surviving generator is the word
itself. Each elimination costs one pass through the current generators. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph.Elimination
open V2XorCatalogue

inductive InSpan (basis : List ℕ) : ℕ → Prop where
  | zero : InSpan basis 0
  | gen {a} : a ∈ basis → InSpan basis a
  | xor {a b} : InSpan basis a → InSpan basis b → InSpan basis (a ^^^ b)

private theorem mono {xs ys : List ℕ} (inc : ∀ a ∈ xs, InSpan ys a) {w} (h : InSpan xs w) :
    InSpan ys w := by induction h with
  | zero => exact .zero
  | gen h => exact inc _ h
  | xor _ _ ih jh => exact .xor ih jh

private theorem same_bit_twice (a b c : ℕ) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

private theorem xor_move (a b c : ℕ) : (a ^^^ c) ^^^ b = (a ^^^ b) ^^^ c := by
  rw [Nat.xor_assoc, Nat.xor_comm c b,← Nat.xor_assoc]

private theorem span_xor {m} (fs : List (Fin m × ℕ)) :
    ∀ a ∈ span fs, ∀ b ∈ span fs, a ^^^ b ∈ span fs := by
  induction fs with
  | nil => simp [span]
  | cons p ps ih =>
    intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (ih _ ha _ hb)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _ ha _ hv,(Nat.xor_assoc ..)⟩)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _ hu _ hb,(xor_move ..).symm⟩)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      rw [same_bit_twice]
      exact List.mem_append_left _ (ih _ hu _ hv)

private theorem span_zero {m} (fs : List (Fin m × ℕ)) : 0 ∈ span fs := by
  induction fs with
  | nil => simp [span]
  | cons _ _ ih => exact List.mem_append_left _ ih

private theorem span_member {m} (fs : List (Fin m × ℕ)) : ∀ p ∈ fs, p.2 ∈ span fs := by
  induction fs with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨0,span_zero _,Nat.zero_xor _⟩)
    · exact List.mem_append_left _ (ih _ hq)

theorem inSpan_iff {m} (fs : List (Fin m × ℕ)) (w : ℕ) :
    InSpan (fs.map Prod.snd) w ↔ w ∈ span fs := by
  constructor
  · intro h
    induction h with
    | zero => exact span_zero fs
    | gen h => obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact span_member fs p hp
    | xor _ _ ih jh => exact span_xor fs _ ih _ jh
  · induction fs generalizing w with
    | nil =>
      intro h
      obtain rfl := List.mem_singleton.mp h
      exact .zero
    | cons p ps ih =>
      intro h
      have lift {b} (hb : InSpan (ps.map Prod.snd) b) : InSpan ((p::ps).map Prod.snd) b :=
        mono (fun a ha => .gen (List.mem_cons_of_mem _ ha)) hb
      rcases List.mem_append.mp h with h | h
      · exact lift (ih _ h)
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact .xor (lift (ih _ hb)) (.gen List.mem_cons_self)

def clear (i p a : ℕ) : ℕ := if a.testBit i then a ^^^ p else a

private theorem clear_linear (i p a b : ℕ) : clear i p (a ^^^ b) = clear i p a ^^^ clear i p b := by
  simp only [clear,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> dsimp
  all_goals
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_xor]
    cases a.testBit j <;> cases b.testBit j <;> cases p.testBit j <;> decide

def eliminate (i : ℕ) (xs : List ℕ) : List ℕ :=
  match xs.find? (fun a => a.testBit i) with
  | none => xs
  | some p => (xs.map (clear i p)).filter (· != 0)

private theorem map_clear {xs : List ℕ} {w : ℕ} (i p : ℕ) (hw : InSpan xs w) :
    InSpan ((xs.map (clear i p)).filter (· != 0)) (clear i p w) := by
  induction hw with
  | zero => simpa [clear] using (InSpan.zero (basis := (xs.map (clear i p)).filter (· != 0)))
  | @gen a ha =>
    by_cases z : clear i p a = 0
    · rw [z]; exact .zero
    · exact .gen (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,ha,rfl⟩,bne_iff_ne.mpr z⟩)
  | xor _ _ ih jh => rw [clear_linear]; exact .xor ih jh

theorem eliminated (i : ℕ) (xs : List ℕ) (w : ℕ) :
    InSpan (eliminate i xs) w ↔ InSpan xs w ∧ w.testBit i = false := by
  unfold eliminate
  cases found : xs.find? (fun a => a.testBit i) with
  | none =>
    have none : ∀ x ∈ xs, x.testBit i = false := by simpa using List.find?_eq_none.mp found
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    induction h with
    | zero => simp
    | gen h => exact none _ h
    | xor _ _ ih jh => simp [Nat.testBit_xor,ih,jh]
  | some p =>
    have hp := List.mem_of_find?_eq_some found
    have one : p.testBit i = true := List.find?_some (p := fun a : ℕ => a.testBit i) found
    constructor
    · intro h
      induction h with
      | zero => exact ⟨.zero,by simp⟩
      | gen h =>
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
        by_cases bit : a.testBit i = true
        · exact ⟨by simpa [clear,bit] using InSpan.xor (InSpan.gen ha) (InSpan.gen hp),
            by simp [clear,bit,Nat.testBit_xor,one]⟩
        · simpa [clear,Bool.eq_false_of_not_eq_true bit] using
            And.intro (InSpan.gen ha) (Bool.eq_false_of_not_eq_true bit)
      | xor _ _ ih jh => exact ⟨.xor ih.1 jh.1,by simp [Nat.testBit_xor,ih.2,jh.2]⟩
    · rintro ⟨h,bit⟩
      simpa [clear,bit] using map_clear i p h

def restrict (coordinates : List ℕ) (xs : List ℕ) : List ℕ :=
  coordinates.foldl (fun generators i => eliminate i generators) xs

theorem restricted (is xs : List ℕ) (w : ℕ) :
    InSpan (restrict is xs) w ↔ InSpan xs w ∧ ∀ i ∈ is, w.testBit i = false := by
  induction is generalizing xs with
  | nil => simp [restrict]
  | cons i is ih =>
    change InSpan (restrict is (eliminate i xs)) w ↔ _
    rw [ih,eliminated]
    simp [and_assoc]

private theorem binary_span (xs : List ℕ) (w : ℕ) :
    (∀ a ∈ xs, a = 0 ∨ a = w) ↔ ∀ t, InSpan xs t → t = 0 ∨ t = w := by
  refine ⟨fun h t ht => ?_,fun h a ha => h _ (.gen ha)⟩
  induction ht with
  | zero => exact .inl rfl
  | gen ha => exact h _ ha
  | xor _ _ ih jh =>
    rcases ih with rfl | rfl <;> rcases jh with rfl | rfl <;> simp

def test (m : ℕ) (fs : List ℕ) (w : ℕ) : Bool :=
  w != 0 && (restrict ((List.range m).filter fun i => !w.testBit i) fs).all (fun a => a == 0 || a == w)

theorem test_eq {m} (fs : List (Fin m × ℕ)) (w : ℕ)
    (bounded : ∀ a ∈ span fs, a < 2^m) : test m (fs.map Prod.snd) w = minimalWord (span fs) w := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,minimalWord,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  apply and_congr_right
  intro _
  rw [binary_span]
  constructor
  · intro h a ha
    by_cases sub : a &&& w = a
    · refine .inl (h a ((restricted ..).mpr ⟨(inSpan_iff ..).mpr ha,?_⟩))
      intro i hi
      have no := (List.mem_filter.mp hi).2
      have eq := congrArg (fun x : ℕ => x.testBit i) sub
      have off : w.testBit i = false := by simpa using no
      simpa [Nat.testBit_and,off] using eq.symm
    · exact .inr sub
  · intro h a ha
    obtain ⟨full,zeros⟩ := (restricted ..).mp ha
    have hit := (inSpan_iff ..).mp full
    rcases h a hit with yes | no
    · exact yes
    · apply False.elim (no _)
      apply (mask_subset_iff (bounded a hit)).mp
      intro e he
      by_contra notin
      have off : w.testBit e.val = false := by simpa [decode] using notin
      have left := zeros e.val (List.mem_filter.mpr ⟨List.mem_range.mpr e.isLt,by simp [off]⟩)
      simp [decode,left] at he

end DistinctCycleLengths.V2MaskGraph.Elimination
