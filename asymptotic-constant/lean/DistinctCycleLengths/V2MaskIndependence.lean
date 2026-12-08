module
public import DistinctCycleLengths.V2MaskCertificate

/-! Distinct fundamental chords make all words in the binary catalogue
distinct. Numerical files therefore need only check the short chord list
for repetitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph
open Finset Mesh V2XorCatalogue

private theorem bit_off (i : ℕ) (fs : List (Fin m × ℕ)) (none : ∀ p ∈ fs, p.2.testBit i = false) :
    ∀ w ∈ span fs, w.testBit i = false := by
  induction fs with
  | nil => simp [span]
  | cons p ps ih =>
    have tail := ih (fun q hq => none q (List.mem_cons_of_mem p hq))
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact tail _ h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      simp [Nat.testBit_xor,tail a ha,none p List.mem_cons_self]

private theorem word_injective (k a b : ℕ) (eq : a ^^^ k = b ^^^ k) : a = b := by
  have h := congrArg (fun w : ℕ => w ^^^ k) eq
  simpa [Nat.xor_assoc] using h

theorem span_nodup (fs : List (Fin m × ℕ)) (indep : ∀ p ∈ fs, ∀ q ∈ fs,
    q.2.testBit p.1.val = decide (q.1 = p.1)) (unique : (fs.map Prod.fst).Nodup) :
    (span fs).Nodup := by
  induction fs with
  | nil => simp [span]
  | cons p ps ih =>
    obtain ⟨fresh,tail_unique⟩ := List.nodup_cons.mp unique
    have tail := ih (fun q hq b hb => indep q (List.mem_cons_of_mem _ hq) b (List.mem_cons_of_mem _ hb)) tail_unique
    have nz : p.2.testBit p.1.val = true := by simpa using indep p List.mem_cons_self p List.mem_cons_self
    have zeros := bit_off p.1.val ps (fun q hq => by
      rw [indep p List.mem_cons_self q (List.mem_cons_of_mem _ hq)]
      exact decide_eq_false (fun eq => fresh (eq ▸ (List.mem_map.mpr ⟨q,hq,rfl⟩))))
    apply List.nodup_append.mpr
    refine ⟨tail,List.Nodup.map_on (fun a _ b _ eq => word_injective _ a b eq) tail,?_⟩
    intro a ha t ht eq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    have bit := congrArg (fun w : ℕ => w.testBit p.1.val) eq
    simp [Nat.testBit_xor,zeros a ha,zeros b hb,nz] at bit

theorem Spectrum.catalogue_nodup (a : Spectrum) (top : a.topologyOK) (words : a.wordsOK)
    (unique : (a.generators.map Prod.fst).Nodup) : a.masks.Nodup := by
  simp only [Spectrum.topologyOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at top
  have proj := fun p hp => (top.1.2 p hp).1.2
  apply (beq_iff_eq.mp words : a.masks = _ ) ▸ List.Nodup.filter _ _
  apply span_nodup _ _ unique
  intro p hp q hq
  have pChord := mem_sdiff.mp ((proj p hp) ▸ mem_singleton_self p.1)
  have iff : q.2.testBit p.1.val = true ↔ q.1 = p.1 := by
    constructor
    · intro hit
      have inm : p.1 ∈ decode a.shape.endpoints.length q.2 := by simpa [decode] using hit
      have := (proj q hq) ▸ mem_sdiff.mpr ⟨inm,pChord.2⟩
      exact (mem_singleton.mp this).symm
    · intro eq
      have h := mem_sdiff.mp ((proj q hq) ▸ mem_singleton_self q.1)
      simpa [decode,eq] using h.1
  exact Bool.eq_iff_iff.mpr (iff.trans decide_eq_true_iff.symm)

def Spectrum.checked (a : Spectrum) (ht : a.topologyOK) (hw : a.wordsOK)
    (unique : (a.generators.map Prod.fst).Nodup) : Spectrum.Verified :=
  ⟨a,ht,hw,a.catalogue_nodup ht hw unique⟩

end DistinctCycleLengths.V2MaskGraph
