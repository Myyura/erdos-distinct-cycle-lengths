module

public import DistinctCycleLengths.MeshForest
public import DistinctCycleLengths.MeshLocalEven
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! In a cyclic block the intersection graph of the fundamental cycles of
any parity forest is connected. The proof uses connectivity after a vertex
is removed to join any given pair of its incident edges by an even subgraph. -/

@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount

open Finset Subdivision
open scoped BigOperators Classical
noncomputable section

variable {m n : ℕ} {G : Edges m n}

def overlapGraph (b : ForestBasis G) : SimpleGraph (Chord b) where
  Adj i j := i ≠ j ∧ ∃ e ∈ b.fund i, e ∈ b.fund j
  symm := ⟨by rintro i j ⟨hn,e,hi,hj⟩; exact ⟨hn.symm,e,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem colour_split (b : ForestBasis G) (c : Chord b → Bool)
    (constant : ∀ i j, (overlapGraph b).Adj i j → c i = c j) :
    ∃ d : Fin m → Bool,
      (∀ i, ∀ e ∈ b.fund i, d e = c i) ∧
      ∀ (s : Finset (Fin m)), EvenEdges G s → ∀ value : Bool,
        EvenEdges G (s.filter (fun e => d e = value)) := by
  let d (e : Fin m) := if h : ∃ i, e ∈ b.fund i then c h.choose else false
  have agrees (i) (e) (he : e ∈ b.fund i) : d e = c i := by
    have hex : ∃ j, e ∈ b.fund j := ⟨i,he⟩
    dsimp [d]; rw [dite_eq_left hex]
    by_cases hi : hex.choose = i
    · rw [hi]
    · exact constant _ _ ⟨hi,e,hex.choose_spec,he⟩
  refine ⟨d,agrees,?_⟩
  intro s hs v
  let I := coordinates b s
  have eq : assemble b (I.filter (fun i => c i = v)) = s.filter (fun e => d e = v) := by
    apply Finset.ext
    intro e
    by_cases h : d e = v
    · have same : (∑ i ∈ I.filter (fun i => c i = v), chi (b.fund i) e) =
          ∑ i ∈ I, chi (b.fund i) e := by
        apply sum_subset (filter_subset ..)
        intro i hi hnot
        have hn : e ∉ b.fund i := by
          intro he; exact hnot (mem_filter.mpr ⟨hi,(agrees i e he).symm.trans h⟩)
        simp [chi,hn]
      have recovered := show e ∈ assemble b I ↔ e ∈ s by rw [reconstruct b hs]
      simpa [assemble,h,same] using recovered
    · have zero : ∑ i ∈ I.filter (fun i => c i = v), chi (b.fund i) e = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : e ∉ b.fund i := fun he => h ((agrees i e he).trans (mem_filter.mp hi).2)
        simp [chi,hn]
      simp [assemble,h,zero]
  rw [← eq]
  exact assemble_even b _

theorem block_connected (hg : isCyclicBlock G = true) :
    VertexConnected G (fun _ => True) (fun _ => True) := by
  simp only [isCyclicBlock,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hg
  rcases hg with ⟨rfl,rfl⟩|⟨loopless,⟨rfl,hm⟩|⟨⟨_,full⟩,_⟩⟩
  · exact ⟨⟨0,trivial⟩,fun _ _ u _ v _ => congrArg _ (Subsingleton.elim u v)⟩
  · refine ⟨⟨0,trivial⟩,?_⟩
    intro c align v _ w _
    let e : Fin m := ⟨0,by omega⟩
    have he := align e trivial trivial trivial
    have hk := loopless e
    generalize (G e).1 = a, (G e).2 = b at he hk
    fin_cases a <;> fin_cases b <;> fin_cases v <;> fin_cases w <;> simp_all
  · simpa using (cut_iff_vertex G _).mp full

private theorem colour_incident {d : Fin m → Bool}
    (split : ∀ s, EvenEdges G s → ∀ v : Bool, EvenEdges G (s.filter (fun e => d e = v)))
    (hg : isCyclicBlock G = true) {v : Fin n} {e f : Fin m}
    (he : (G e).1 = v ∨ (G e).2 = v) (hf : (G f).1 = v ∨ (G f).2 = v) :
    d e = d f := by
  by_contra hn
  have nef : e ≠ f := fun heq => hn (congrArg d heq)
  obtain ⟨s,hs,hit⟩ := local_pair hg nef he hf
  have loopless : (G e).1 ≠ (G e).2 := by
    simp only [isCyclicBlock,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hg
    rcases hg with ⟨rfl,-⟩|⟨l,-⟩
    · exact (nef (Subsingleton.elim _ _)).elim
    · exact l e
  have z := split s hs (d e) v
  rw [boundary_chi] at z
  rw [sum_eq_single e] at z
  · have hes : e ∈ s := (hit _ he).mpr (Or.inl rfl)
    rcases he with h|h
    · have off : (G e).2 ≠ v := h ▸ Ne.symm loopless
      simp [boundary,degree,chi,hes,h,off] at z
    · have off : (G e).1 ≠ v := h ▸ loopless
      simp [boundary,degree,chi,hes,h,off] at z
  · intro g _ hg'
    by_cases z : (G g).1 = v ∨ (G g).2 = v
    · have zero : g ∉ s.filter (fun a => d a = d e) := by
        intro mem
        obtain ⟨gs,gd⟩ := mem_filter.mp mem
        rcases (hit _ z).mp gs with eq|eq
        · exact hg' eq
        · exact hn (eq ▸ gd.symm)
      simp [chi,zero]
    · push Not at z
      simp [boundary,degree,z.1,z.2]
  · simp

theorem overlap_preconnected (b : ForestBasis G) (hg : isCyclicBlock G = true) :
    (overlapGraph b).Preconnected := by
  intro i j
  let c (k : Chord b) := decide ((overlapGraph b).Reachable i k)
  have conn (a b' : Chord b) (edge : (overlapGraph b).Adj a b') : c a = c b' := by
    apply decide_eq_decide.mpr
    exact ⟨fun h => h.trans edge.reachable, fun h => h.trans edge.symm.reachable⟩
  obtain ⟨d,agree,split⟩ := colour_split b c conn
  let atVertex (v : Fin n) := if h : ∃ e, (G e).1 = v ∨ (G e).2 = v then d h.choose else false
  have colour (v) (e) (he : (G e).1 = v ∨ (G e).2 = v) : atVertex v = d e := by
    have h : ∃ f, (G f).1 = v ∨ (G f).2 = v := ⟨e,he⟩
    dsimp [atVertex]; rw [dite_eq_left h]
    exact colour_incident split hg h.choose_spec he
  have aligned (e : Fin m) : atVertex (G e).1 = atVertex (G e).2 :=
    (colour _ e (Or.inl rfl)).trans (colour _ e (Or.inr rfl)).symm
  have colours := (block_connected hg).2 atVertex (fun e _ _ _ => aligned e)
    (G i.val).1 trivial (G j.val).1 trivial
  rw [colour _ i.val (Or.inl rfl),colour _ j.val (Or.inl rfl)] at colours
  have own (k : Chord b) : k.val ∈ b.fund k := by
    have hh : k.val ∈ b.fund k \ b.forest := by rw [b.chord]; simp
    exact (mem_sdiff.mp hh).1
  rw [agree i i.val (own i),agree j j.val (own j)] at colours
  simpa [c,SimpleGraph.Reachable.refl] using colours.symm

end
end DistinctCycleLengths.Mesh.EarCount
