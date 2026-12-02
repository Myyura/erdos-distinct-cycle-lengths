module

public import DistinctCycleLengths.MeshRelabel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset

/-! Binary edge boundaries of the actual labelled multigraphs, and minimal
nonempty even edge sets. Loops contribute both of their ends at one vertex. -/

@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision
open scoped BigOperators symmDiff Classical
variable {m n : ℕ}

def boundary (G : Edges m n) (s : Finset (Fin m)) (v : Fin n) : ZMod 2 := (degree G s v : ℕ)

def EvenEdges (G : Edges m n) (s : Finset (Fin m)) : Prop := ∀ v, boundary G s v = 0

def MinimalEven (G : Edges m n) (s : Finset (Fin m)) : Prop :=
  s.Nonempty ∧ EvenEdges G s ∧ ∀ t ⊆ s, EvenEdges G t → t = ∅ ∨ t = s

theorem handshaking (G : Edges m n) (s : Finset (Fin m)) :
    ∑ v, degree G s v = 2*s.card := by
  unfold degree
  rw [sum_comm]
  simp [sum_add_distrib, Nat.mul_comm]

theorem total_boundary (G : Edges m n) (s : Finset (Fin m)) :
    ∑ v, boundary G s v = 0 := by
  simp only [boundary, ← Nat.cast_sum, handshaking, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem boundary_symmetric_difference (G : Edges m n) (s t : Finset (Fin m)) (v : Fin n) :
    boundary G (s ∆ t) v = boundary G s v + boundary G t v := by
  let val (e : Fin m) : ℕ := (if (G e).1 = v then 1 else 0) + (if (G e).2 = v then 1 else 0)
  have form (a : Finset (Fin m)) : boundary G a v =
      ∑ e, if e ∈ a then (val e : ZMod 2) else 0 := by simp [boundary,degree,val]
  simp only [form, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;>
    simp [mem_symmDiff, hs, ht, ZModModule.add_self]

theorem zero_off_support (G : Edges m n) {s t : Finset (Fin m)} (ht : t ⊆ s)
    {v : Fin n} (hv : v ∉ support G s) : boundary G t v = 0 := by
  have hs : support G t ⊆ support G s :=
    union_subset_union (image_mono _ ht) (image_mono _ ht)
  have h0 : degree G t v = 0 := Nat.eq_zero_of_not_pos fun h =>
    hv (hs ((support_degree ..).mpr h))
  simp [boundary,h0]

/-- Forest inequality, obtained by injecting edge subsets into all vertex
parities except at one anchor. It also applies to an edge set inside a
larger supported vertex set. -/
theorem independent_card {G : Edges m n} {A : Finset (Fin m)} {U : Finset (Fin n)}
    (hU : support G A ⊆ U) {v : Fin n} (hv : v ∈ U)
    (indep : ∀ S ⊆ A, EvenEdges G S → S = ∅) : A.card ≤ U.card-1 := by
  let code (s : ↥A.powerset) (w : ↥(U.erase v)) := boundary G s.val w.val
  have inj : Function.Injective code := by
    intro x y eq
    have hx := mem_powerset.mp x.property
    have hy := mem_powerset.mp y.property
    have sub : x.val ∆ y.val ⊆ A := by
      intro e he; rcases mem_symmDiff.mp he with h|h; exact hx h.1; exact hy h.1
    have hom : ∀ w ≠ v, boundary G (x.val ∆ y.val) w = 0 := by
      intro w hw
      by_cases h : w ∈ U
      · have he := congrFun eq (⟨w,mem_erase.mpr ⟨hw,h⟩⟩ : ↥(U.erase v))
        change boundary G x.val w = boundary G y.val w at he
        rw [boundary_symmetric_difference, he,ZModModule.add_self]
      · exact zero_off_support G sub (fun hs => h (hU hs))
    have zero : EvenEdges G (x.val ∆ y.val) := by
      intro w
      by_cases h : w = v
      · subst w
        have z := total_boundary G (x.val ∆ y.val)
        rwa [sum_eq_single v (fun w _ hw => hom w hw) (by simp)] at z
      · exact hom w h
    exact Subtype.ext (symmDiff_eq_empty.mp (indep _ sub zero))
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe, card_powerset, Fintype.card_fun, ZMod.card, card_erase_of_mem hv] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- A minimal even set is unicyclic by the parity bound and handshaking. -/
theorem minimal_card_le_support {G : Edges m n} {s : Finset (Fin m)} (hs : MinimalEven G s) :
    s.card ≤ (support G s).card := by
  obtain ⟨e,he⟩ := hs.1
  have hv : (G e).1 ∈ support G s := mem_union_left _ (mem_image_of_mem _ he)
  have inc : support G (s.erase e) ⊆ support G s :=
    union_subset_union (image_mono _ (erase_subset ..)) (image_mono _ (erase_subset ..))
  have h := independent_card inc hv (fun t ht hzero => by
    rcases hs.2.2 t (ht.trans (erase_subset ..)) hzero with h|h
    · exact h
    · subst t; exact (notMem_erase e s (ht he)).elim)
  rw [card_erase_of_mem he] at h
  have := card_pos.mpr ⟨_,hv⟩
  omega

/-- Colouring the vertices of an even graph with monochromatic edges
restricts its even edge set to an even edge set in each colour. -/
theorem even_filter_colour {G : Edges m n} {s : Finset (Fin m)} (hs : EvenEdges G s)
    (c : Fin n → Bool) (align : ∀ e ∈ s, c (G e).1 = c (G e).2) (b : Bool) :
    EvenEdges G (s.filter (fun e => c (G e).1 = b)) := by
  intro v
  unfold boundary degree
  rw [sum_filter]
  by_cases h : c v = b
  · apply Eq.trans _ (hs v)
    unfold boundary degree
    congr 1
    refine sum_congr rfl fun e he => ?_
    by_cases hc : c (G e).1 = b
    · simp [hc]
    · have dem : (G e).1 ≠ v := fun eq => hc (eq ▸ h)
      have dem' : (G e).2 ≠ v := fun eq => hc ((align e he).trans (eq ▸ h))
      simp [hc,dem,dem']
  · have z : ∀ e ∈ s, c (G e).1 = b → (G e).1 ≠ v ∧ (G e).2 ≠ v := by
      intro e he h1
      exact ⟨fun eq => h (eq ▸ h1),fun eq => h (eq ▸ (align e he).symm.trans h1)⟩
    push_cast
    apply sum_eq_zero
    intro e he
    by_cases hh : c (G e).1 = b
    · simp [hh,(z e he hh).1,(z e he hh).2]
    · simp [hh]

theorem minimal_cycle {G : Edges m n} {s : Finset (Fin m)} (hs : MinimalEven G s) :
    Cycle G s := by
  have conn : ColorConnected G s := by
    refine ⟨hs.1,?_⟩
    intro c align e he f hf
    let t := s.filter (fun z => c (G z).1 = c (G e).1)
    have he' : e ∈ t := mem_filter.mpr ⟨he,rfl⟩
    rcases hs.2.2 t (filter_subset ..) (even_filter_colour hs.2.1 c align _) with h|h
    · simp [h] at he'
    · exact (mem_filter.mp (show f ∈ t by rwa [h])).2.symm
  refine ⟨conn,?_⟩
  let U := support G s
  have ge (v) (hv : v ∈ U) : 2 ≤ degree G s v := by
    have p := (support_degree ..).mp hv
    obtain ⟨z,hz⟩ := ZMod.natCast_eq_zero_iff_even.mp (hs.2.1 v)
    omega
  have hsums : ∑ v ∈ U, degree G s v = 2*s.card := by
    rw [← handshaking G s]
    refine sum_subset (subset_univ _) fun v _ h => ?_
    exact Nat.eq_zero_of_not_pos fun hp => h ((support_degree ..).mpr hp)
  intro v
  by_cases hv : v ∈ U
  · right
    by_contra hn
    have hg := ge v hv
    have less := Finset.sum_lt_sum (f := fun _ : Fin n => 2) (g := degree G s)
      (fun w hw => ge w hw) ⟨v,hv,by omega⟩
    rw [hsums] at less
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at less
    have hcard : s.card ≤ U.card := minimal_card_le_support hs
    omega
  · exact Or.inl (Nat.eq_zero_of_not_pos (fun hp => hv ((support_degree ..).mpr hp)))

end DistinctCycleLengths.Mesh.EarCount
