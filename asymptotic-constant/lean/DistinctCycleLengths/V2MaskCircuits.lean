module
public import DistinctCycleLengths.V2MaskGraph

/-! In the binary cycle space the circuits are exactly the minimal
nonzero words under bitwise inclusion. This check uses integer masks for
all enumerated words, without constructing their edge finsets. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph
open Finset Mesh Mesh.Subdivision Mesh.EarCount V2XorCatalogue V2CutCatalogue
open scoped symmDiff
variable {m n : ℕ}

theorem mask_subset_iff {a b : ℕ} (bounded : a < 2^m) :
    decode m a ⊆ decode m b ↔ a &&& b = a := by
  constructor
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases atBit : a.testBit i = true
    · have hi : i < m := by
        by_contra! beyond
        have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide) beyond))
        simp [atBit] at hz
      have mem : (⟨i,hi⟩ : Fin m) ∈ decode m a := by simpa [decode] using atBit
      have hit : b.testBit i = true := by simpa [decode] using sub mem
      simp [atBit,hit]
    · simp [Bool.eq_false_of_not_eq_true atBit]
  · intro h i hi
    have hit : a.testBit i.val = true := by simpa [decode] using hi
    have bit := congrArg (fun k : ℕ => k.testBit i.val) h
    simpa [decode,Nat.testBit_and, hit] using bit

theorem decode_injective_of_lt {a b : ℕ} (ha : a < 2^m) (hb : b < 2^m)
    (same : decode m a = decode m b) : a = b := by
  have left := (mask_subset_iff ha).mp same.le
  have right := (mask_subset_iff hb).mp same.ge
  exact left.symm.trans ((Nat.and_comm ..).trans right)

private theorem even_span (G : Edges m n) (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs, EvenEdges G (decode m p.2)) :
    ∀ w ∈ span fs, EvenEdges G (decode m w) := by
  induction fs with
  | nil =>
    intro w hw
    have := List.mem_singleton.mp hw
    subst w
    simp [EvenEdges,boundary,Subdivision.degree]
  | cons p ps ih =>
    have tail := ih (fun q hq => basis q (List.mem_cons_of_mem _ hq))
    intro w hw
    obtain h | h := List.mem_append.mp hw
    · exact tail w h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      rw [decode_xor]
      intro i
      rw [boundary_symmetric_difference,tail v hv i,basis p List.mem_cons_self i,add_zero]

def minimalWord (candidates : List ℕ) (w : ℕ) : Bool :=
  w != 0 && candidates.all fun a => a == 0 || a == w || a &&& w != a

theorem mask_circuits (G : Edges m n) (tree : Finset (Fin m))
    (side : Fin m → Finset (Fin n)) (cuts : isolates G tree side) (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs, EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree = {p.1})
    (cover : ∀ e ∉ tree, e ∈ fs.map Prod.fst)
    (bounded : ∀ w ∈ span fs, w < 2^m) :
    MaskList G ((span fs).filter (minimalWord (span fs))) := by
  have zeros : 0 < 2^m := by positivity
  have reconstruct (s : Finset (Fin m)) (ev : EvenEdges G s) :=
    reconstruct_words G tree side cuts fs basis s ev (fun e _ => cover e)
  have even := even_span G fs (fun a ha => (basis a ha).1)
  ext s
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter,minimalWord,Bool.and_eq_true,
    bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq, mem_cycles_iff]
  constructor
  · rintro ⟨w,⟨hw,nz,minim⟩,rfl⟩
    apply minimal_cycle
    refine ⟨Finset.nonempty_iff_ne_empty.mpr (fun hz => nz (decode_injective_of_lt (bounded w hw)
      zeros (hz.trans (decode_zero m).symm))),even w hw,?_⟩
    intro t sub ev
    obtain ⟨a,ha,rfl⟩ := reconstruct t ev
    rcases minim a ha with (rfl | rfl) | ex
    · exact .inl (decode_zero m)
    · exact .inr rfl
    · exact (ex ((mask_subset_iff (bounded a ha)).mp sub)).elim
  · intro hs
    obtain ⟨ne,ev,minim⟩ := cycle_minimal hs
    obtain ⟨w,hw,rfl⟩ := reconstruct s ev
    refine ⟨w,⟨hw,fun eq => ne.ne_empty (eq ▸ decode_zero m),?_⟩,rfl⟩
    intro a ha
    by_cases bitSub : a &&& w = a
    · rcases minim _ ((mask_subset_iff (bounded a ha)).mpr bitSub) (even a ha) with h | h
      · exact .inl (.inl (decode_injective_of_lt (bounded a ha) zeros (h.trans (decode_zero m).symm)))
      · exact .inl (.inr (decode_injective_of_lt (bounded a ha) (bounded w hw) h))
    · exact .inr bitSub

theorem span_sublist {small big : List (Fin m × ℕ)} (sub : small.Sublist big) :
    ∀ a ∈ span small, a ∈ span big := by
  induction sub with
  | slnil => exact fun _ h => h
  | cons p h ih => exact fun a ha => List.mem_append_left _ (ih a ha)
  | cons_cons p h ih =>
    intro a ha
    rcases List.mem_append.mp ha with hit | hit
    · exact List.mem_append_left _ (ih a hit)
    · rcases List.mem_map.mp hit with ⟨b,hb,rfl⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨b,ih b hb,rfl⟩)

/-- Any subcycle uses only the chords of the candidate being tested. -/
def scopedTest (fs : List (Fin m × ℕ)) (w : ℕ) :=
  minimalWord (span (fs.filter fun p => w.testBit p.1.val)) w

theorem scoped_circuits (G : Edges m n) (tree : Finset (Fin m))
    (side : Fin m → Finset (Fin n)) (cuts : isolates G tree side) (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs, EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree = {p.1})
    (cover : ∀ e ∉ tree, e ∈ fs.map Prod.fst)
    (bounded : ∀ w ∈ span fs, w < 2^m) :
    MaskList G ((span fs).filter (scopedTest fs)) := by
  refine Eq.mpr (congrArg (MaskList G) ?_) (mask_circuits G tree side cuts fs basis cover bounded)
  apply List.filter_congr
  intro w hw
  let chosen := fs.filter fun p => w.testBit p.1.val
  have inc := span_sublist (List.filter_sublist (p := fun p : Fin m × ℕ => w.testBit p.1.val) (l := fs))
  have even := even_span G fs (fun p hp => (basis p hp).1)
  have restricted (a : ℕ) (ha : a ∈ span fs) (sub : a &&& w = a) : a ∈ span chosen := by
    have edgeSub := (mask_subset_iff (bounded a ha)).mpr sub
    have localCover : ∀ e ∈ decode m a, e ∉ tree → e ∈ chosen.map Prod.fst := by
      intro e he et
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (cover e et)
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simpa [decode] using edgeSub he⟩,rfl⟩
    obtain ⟨b,hb,eq⟩ := reconstruct_words G tree side cuts chosen
      (fun p hp => basis p (List.mem_filter.mp hp).1) (decode m a) (even a ha) localCover
    exact (decode_injective_of_lt (bounded b (inc _ hb)) (bounded a ha) eq) ▸ hb
  apply Bool.eq_iff_iff.mpr
  simp only [scopedTest,minimalWord,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨nz,test⟩
    refine ⟨nz,fun a ha => ?_⟩
    by_cases sub : a &&& w = a
    · exact test a (restricted a ha sub)
    · exact .inr sub
  · rintro ⟨nz,test⟩
    exact ⟨nz,fun a ha => test a (inc a ha)⟩

end DistinctCycleLengths.V2MaskGraph
