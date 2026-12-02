module

public import DistinctCycleLengths.MeshParity
public import Mathlib.Data.Finset.Max

/-! Binary fundamental cycles for labelled multigraphs. The spanning forest
is selected as a maximal edge set with no nonempty even subset. -/

@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount

open Finset Subdivision
open scoped BigOperators symmDiff Classical
noncomputable section

variable {m n : ℕ}

def Independent (G : Edges m n) (T : Finset (Fin m)) :=
  ∀ s ⊆ T, EvenEdges G s → s = ∅

structure ForestBasis (G : Edges m n) where
  forest : Finset (Fin m)
  independent : Independent G forest
  fund : {e : Fin m // e ∉ forest} → Finset (Fin m)
  even : ∀ i, EvenEdges G (fund i)
  chord : ∀ i, fund i \ forest = {i.val}

/-- Extend a forest maximal by cardinality to fundamental cycle coordinates. -/
theorem basis_of_maximum (G : Edges m n) (T : Finset (Fin m)) (ind : Independent G T)
    (maximal : ∀ s, Independent G s → s.card ≤ T.card) : ∃ b : ForestBasis G, b.forest = T := by
  have add (e : {e : Fin m // e ∉ T}) : ∃ s, EvenEdges G s ∧ s \ T = {e.val} := by
    have fail : ¬ Independent G (insert e.val T) := by
      intro hh
      have hle := maximal _ hh
      rw [card_insert_of_notMem e.property] at hle
      omega
    unfold Independent at fail
    push Not at fail
    obtain ⟨s,hst,hs,hne⟩ := fail
    have mem : e.val ∈ s := by
      by_contra hn
      exact hne.ne_empty (ind s (fun i hi => (mem_insert.mp (hst hi)).resolve_left (fun eq => hn (eq ▸ hi))) hs)
    refine ⟨s,hs,?_⟩
    ext i
    simp only [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨hi,hn⟩; exact (mem_insert.mp (hst hi)).resolve_right hn
    · rintro rfl; exact ⟨mem,e.property⟩
  choose f ev ch using add
  exact ⟨⟨T,ind,f,ev,ch⟩,rfl⟩

theorem basis_maximal (G : Edges m n) : ∃ b : ForestBasis G, ∀ s, Independent G s → s.card ≤ b.forest.card := by
  let good := univ.filter (Independent G)
  have emp : ∅ ∈ good := by simp [good, Independent]
  obtain ⟨T,hT,hmax⟩ := exists_max_image good card ⟨∅,emp⟩
  have h : ∀ s, Independent G s → s.card ≤ T.card := fun s hs => hmax s (mem_filter.mpr ⟨mem_univ _,hs⟩)
  obtain ⟨b,hb⟩ := basis_of_maximum G T (mem_filter.mp hT).2 h
  exact ⟨b,hb ▸ h⟩

theorem exists_forest_basis (G : Edges m n) : Nonempty (ForestBasis G) :=
  ⟨(basis_maximal G).choose⟩

abbrev Chord {G : Edges m n} (b : ForestBasis G) := {e : Fin m // e ∉ b.forest}

def coordinates {G : Edges m n} (b : ForestBasis G) (s : Finset (Fin m)) : Finset (Chord b) :=
  univ.filter (fun i => i.val ∈ s)

theorem chords_card {G : Edges m n} (b : ForestBasis G) (hn : 0 < n) :
    m + 1 - n ≤ Fintype.card (Chord b) := by
  let v : Fin n := ⟨0,hn⟩
  have h := independent_card (G := G) (U := univ) (subset_univ _) (mem_univ v) b.independent
  have c := Fintype.card_subtype_compl (fun e : Fin m => e ∈ b.forest)
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    (show m + 1 - n ≤ Fintype.card (Chord b) from by
      rw [c]
      simp only [card_univ,Fintype.card_fin,Fintype.card_coe] at h ⊢
      omega)

theorem even_determined {G : Edges m n} (b : ForestBasis G) {s t : Finset (Fin m)}
    (hs : EvenEdges G s) (ht : EvenEdges G t) (h : coordinates b s = coordinates b t) : s = t := by
  have z : EvenEdges G (s ∆ t) := by intro v; rw [boundary_symmetric_difference,hs,ht,zero_add]
  have sub : s ∆ t ⊆ b.forest := by
    intro e he
    by_contra hn
    let i : Chord b := ⟨e,hn⟩
    have hh : e ∈ s ↔ e ∈ t := by
      simpa [coordinates,i] using (show i ∈ coordinates b s ↔ i ∈ coordinates b t by rw [h])
    rcases mem_symmDiff.mp he with h|h
    · exact h.2 (hh.mp h.1)
    · exact h.2 (hh.mpr h.1)
  exact symmDiff_eq_empty.mp (b.independent _ sub z)

def chi {α : Type*} [DecidableEq α] (s : Finset α) (e : α) : ZMod 2 :=
  if e ∈ s then 1 else 0

def assemble {G : Edges m n} (b : ForestBasis G) (I : Finset (Chord b)) : Finset (Fin m) :=
  univ.filter (fun e => ∑ i ∈ I, chi (b.fund i) e ≠ 0)

theorem chi_assemble {G : Edges m n} (b : ForestBasis G) (I : Finset (Chord b)) (e : Fin m) :
    chi (assemble b I) e = ∑ i ∈ I, chi (b.fund i) e := by
  have dich : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  change (if e ∈ univ.filter (fun f => ∑ i ∈ I, chi (b.fund i) f ≠ 0) then 1 else 0) = _
  simp only [mem_filter, mem_univ, true_and]
  rcases dich (∑ i ∈ I, chi (b.fund i) e) with h|h <;> simp [h]

theorem boundary_chi (G : Edges m n) (s : Finset (Fin m)) (v : Fin n) :
    boundary G s v = ∑ e, chi s e * boundary G {e} v := by
  simp [chi,boundary,degree,ite_mul]

theorem assemble_even {G : Edges m n} (b : ForestBasis G) (I : Finset (Chord b)) :
    EvenEdges G (assemble b I) := by
  intro v
  rw [boundary_chi]
  simp_rw [chi_assemble, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => (boundary_chi G (b.fund i) v).symm.trans (b.even i v)

theorem coordinates_assemble {G : Edges m n} (b : ForestBasis G) (I : Finset (Chord b)) :
    coordinates b (assemble b I) = I := by
  have fund (i j : Chord b) : i.val ∈ b.fund j ↔ j = i := by
    have h := show i.val ∈ b.fund j \ b.forest ↔ i.val ∈ ({j.val} : Finset (Fin m)) by rw [b.chord]
    simpa [i.property, Subtype.ext_iff, eq_comm] using h
  apply Finset.ext
  intro i
  simp only [coordinates, assemble, mem_filter, mem_univ, true_and]
  simp_rw [chi, fund i]
  rw [sum_ite_eq']
  by_cases hi : i ∈ I <;> simp [hi]

theorem reconstruct {G : Edges m n} (b : ForestBasis G) {s : Finset (Fin m)} (hs : EvenEdges G s) :
    assemble b (coordinates b s) = s :=
  even_determined b (assemble_even b _) hs (coordinates_assemble ..)

end
end DistinctCycleLengths.Mesh.EarCount
