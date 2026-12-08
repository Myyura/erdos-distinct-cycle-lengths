module
public import DistinctCycleLengths.V2CutCatalogue

/-! Kernel-checkable enumeration of the binary cycle space using masks
of fundamental cycles. Taking one symmetric difference per chord avoids
recomputing subtree parities for every cycle candidate. -/
@[expose] public section
namespace DistinctCycleLengths.V2XorCatalogue
open Finset Mesh Mesh.EarCount Mesh.Subdivision V2CutCatalogue
open scoped symmDiff
variable {m n : ℕ}

def decode (m word : ℕ) : Finset (Fin m) := univ.filter (fun e => word.testBit e.val)
def span {m} : List (Fin m × ℕ) → List ℕ
  | [] => [0]
  | p::ps => let words := span ps; words ++ words.map (fun w => w ^^^ p.2)

@[simp] theorem decode_zero (m : ℕ) : decode m 0 = ∅ := by simp [decode]

theorem decode_xor (a b : ℕ) : decode m (a ^^^ b) = decode m a ∆ decode m b := by
  ext i
  simp only [decode, mem_symmDiff, mem_filter, mem_univ, true_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem span_length {m : ℕ} (fs : List (Fin m × ℕ)) : (span fs).length = 2^fs.length := by
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [span, ih, pow_succ, Nat.mul_two]

private theorem even_xor (G : Edges m n) {S T : Finset (Fin m)} (a : EvenEdges G S) (b : EvenEdges G T) :
    EvenEdges G (S ∆ T) := fun v => by rw [boundary_symmetric_difference, a v, b v, add_zero]

theorem reconstruct_words (G : Edges m n) (tree : Finset (Fin m))
    (side : Fin m → Finset (Fin n)) (cuts : isolates G tree side)
    (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs, EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree = {p.1})
    (S : Finset (Fin m)) (even : EvenEdges G S)
    (covered : ∀ e ∈ S, e ∉ tree → e ∈ fs.map Prod.fst) :
    ∃ w ∈ span fs, decode m w = S := by
  induction fs generalizing S with
  | nil =>
    have emp : S \ tree = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact List.not_mem_nil (covered e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
    have h := reconstruct G tree side cuts S (circulation_iff.mpr even)
    have es : S = ∅ := by simpa [emp,recover] using h.symm
    exact ⟨0,by simp [span],by simp [es]⟩
  | cons p ps ih =>
    have tail := fun a (ha : a ∈ ps) => basis a (List.mem_cons_of_mem _ ha)
    obtain ⟨step, single⟩ := basis p List.mem_cons_self
    have chord : p.1 ∈ decode m p.2 ∧ p.1 ∉ tree := mem_sdiff.mp (single ▸ mem_singleton_self p.1)
    by_cases take : p.1 ∈ S
    · have sub (e : Fin m) (he : e ∈ S ∆ decode m p.2) (et : e ∉ tree) : e ∈ ps.map Prod.fst := by
        rcases mem_symmDiff.mp he with ⟨ins,off⟩ | ⟨hit,absent⟩
        · have h := covered e ins et
          rw [List.map_cons, List.mem_cons] at h
          exact h.resolve_left (fun eq => off (eq ▸ chord.1))
        · have eq : e = p.1 := mem_singleton.mp (single ▸ mem_sdiff.mpr ⟨hit,et⟩)
          exact (absent (eq ▸ take)).elim
      obtain ⟨w,hw,eq⟩ := ih tail (S ∆ decode m p.2) (even_xor G even step) sub
      refine ⟨w ^^^ p.2, List.mem_append_right _ (List.mem_map.mpr ⟨w,hw,rfl⟩), ?_⟩
      rw [decode_xor,eq,symmDiff_symmDiff_cancel_right]
    · have sub (e : Fin m) (he : e ∈ S) (et : e ∉ tree) : e ∈ ps.map Prod.fst := by
        have h := covered e he et
        rw [List.map_cons,List.mem_cons] at h
        exact h.resolve_left (fun eq => take (eq ▸ he))
      obtain ⟨w,hw,eq⟩ := ih tail S even sub
      exact ⟨w,List.mem_append_left _ hw,eq⟩

theorem catalogue (G : Edges m n) (tree : Finset (Fin m))
    (side : Fin m → Finset (Fin n)) (cuts : isolates G tree side) (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs, EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree = {p.1})
    (cover : ∀ e ∉ tree, e ∈ fs.map Prod.fst) :
    Mesh.cycles G = (((span fs).map (decode m)).toFinset.filter (fun s => Mesh.isCycleSet G s)) := by
  ext S
  constructor
  · intro h
    obtain ⟨w,hw,eq⟩ := reconstruct_words G _ _ cuts fs basis S
      (cycle_minimal ((mem_cycles_iff ..).mp h)).2.1 (fun e _ => cover e)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,eq⟩),(mem_filter.mp h).2⟩
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

end DistinctCycleLengths.V2XorCatalogue
