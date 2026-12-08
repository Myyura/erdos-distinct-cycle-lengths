import Q4.Candidate.CompleteInput

/-! Relabelling the finite input does not change the free-colouring decision
problem.  This lets the executable construction use its explicit catalogue
enumeration rather than the historical proof-only `Fintype.equivFin` choice. -/
namespace Q4.Candidate.FiniteReindexing
open Q4.Candidate.ConvexSeparation Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteInput
open scoped BigOperators

def orderedPair {N : ℕ} (i j : Fin N) (h : i ≠ j) : Inner N :=
  if hij : i < j then ⟨(i,j),hij⟩
    else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hij) h.symm⟩

theorem orderedPair_comm {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    orderedPair i j h = orderedPair j i h.symm := by
  by_cases hij : i < j
  · have hji : ¬ j < i := not_lt_of_ge hij.le
    simp [orderedPair,hij,hji]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) h.symm
    simp [orderedPair,hij,hji]

def renameEdge {N : ℕ} (e : Equiv.Perm (Fin N)) (f : Inner N) : Inner N :=
  orderedPair (e f.val.1) (e f.val.2) (e.injective.ne (ne_of_lt f.property))

theorem renameEdge_inverse {N : ℕ} (e : Equiv.Perm (Fin N)) (f : Inner N) :
    renameEdge e.symm (renameEdge e f) = f := by
  by_cases h : e f.val.1 < e f.val.2
  · simp [renameEdge,orderedPair,h,Equiv.symm_apply_apply,f.property]
  · have hf : ¬f.val.2 < f.val.1 := not_lt_of_ge f.property.le
    simp [renameEdge,orderedPair,h,Equiv.symm_apply_apply,hf]

def edgeEquiv {N : ℕ} (e : Equiv.Perm (Fin N)) : Inner N ≃ Inner N where
  toFun := renameEdge e
  invFun := renameEdge e.symm
  left_inv := renameEdge_inverse e
  right_inv := renameEdge_inverse e.symm

theorem properCross_reverse_second (a b c d : Point) :
    ProperCross a b d c ↔ ProperCross a b c d :=
  (properCross_swap_edges _ _ _ _).trans
    ((properCross_reverse_first _ _ _ _).symm.trans (properCross_swap_edges _ _ _ _))

theorem plainCross_rename {N : ℕ} (coords : Fin N → Point) (e : Equiv.Perm (Fin N))
    (f g : Inner N) :
    plainCross coords (renameEdge e f) (renameEdge e g) ↔
      plainCross (coords ∘ e) f g := by
  unfold plainCross renameEdge orderedPair
  split_ifs <;> first
    | exact Iff.rfl
    | exact properCross_reverse_second _ _ _ _
    | exact (properCross_reverse_first _ _ _ _).symm
    | exact (properCross_reverse_first _ _ _ _).symm.trans
        (properCross_reverse_second _ _ _ _)

theorem energy_reindex {N : ℕ} (coords : Fin N → Point) (e : Equiv.Perm (Fin N))
    (chi : Inner N → Bool) :
    plainEnergy (coords ∘ e) (chi ∘ renameEdge e) = plainEnergy coords chi := by
  have hsum : (∑ f, ∑ g, plainWeight (coords ∘ e) (chi ∘ renameEdge e) f g) =
      ∑ f, ∑ g, plainWeight coords chi f g := by
    have hw (f g : Inner N) :
        plainWeight (coords ∘ e) (chi ∘ renameEdge e) f g =
          plainWeight coords chi (renameEdge e f) (renameEdge e g) := by
      have hc := plainCross_rename coords e f g
      simp only [plainWeight,Function.comp_apply]
      rw [hc]
    simp_rw [hw]
    have hg (f : Inner N) := (edgeEquiv e).sum_comp (fun g => plainWeight coords chi f g)
    simp only [edgeEquiv,Equiv.coe_fn_mk] at hg
    simp_rw [hg]
    exact (edgeEquiv e).sum_comp (fun f => ∑ g, plainWeight coords chi f g)
  rw [←plainEnergy_double_sum,←plainEnergy_double_sum] at hsum
  linarith

theorem decision_reindex {N : ℕ} (coords : Fin N → Point) (e : Equiv.Perm (Fin N)) (K : ℤ) :
    (∃ chi : Inner N → Bool, (Q4.monoCount (plainPairs (coords ∘ e)).toList chi : ℤ) ≤ K) ↔
      ∃ chi : Inner N → Bool, (Q4.monoCount (plainPairs coords).toList chi : ℤ) ≤ K := by
  have convert_bound {p q : Fin N → Point} {c d : Inner N → Bool}
      (h : plainEnergy p c = plainEnergy q d) :
      (Q4.monoCount (plainPairs p).toList c : ℤ) = Q4.monoCount (plainPairs q).toList d := by
    unfold plainEnergy at h
    exact_mod_cast h
  constructor
  · rintro ⟨chi,hchi⟩
    refine ⟨chi ∘ renameEdge e.symm, ?_⟩
    have hh := energy_reindex (coords ∘ e) e.symm chi
    have hp : (coords ∘ e) ∘ e.symm = coords := by funext v; simp
    rw [hp] at hh
    rw [convert_bound hh]
    exact hchi
  · rintro ⟨chi,hchi⟩
    refine ⟨chi ∘ renameEdge e, ?_⟩
    rw [convert_bound (energy_reindex coords e chi)]
    exact hchi

#print axioms orderedPair_comm
#print axioms renameEdge_inverse
#print axioms plainCross_rename
#print axioms energy_reindex
#print axioms decision_reindex
end Q4.Candidate.FiniteReindexing
