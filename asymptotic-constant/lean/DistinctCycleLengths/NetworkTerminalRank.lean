module
public import DistinctCycleLengths.NetworkRootCount
public import DistinctCycleLengths.StructureSplitting

/-! A connected two-terminal network whose marked closure is a block has
at least its connected Euler rank plus one many distinct terminal paths. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset Mesh Mesh.Subdivision Mesh.EarCount TwoTrees Structure
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

def markedClosure (g : E → V × V) (u v : V) : Option E → V × V
  | none => (u,v)
  | some e => g e

theorem network_terminal_count (g : E → V × V) {u v : V} (ne : u ≠ v)
    (conn : Whole g) (nl : ∀ e,(g e).1 ≠ (g e).2)
    (closed : BiconnectedOn (markedClosure g u v) univ univ) :
    (Fintype.card E+1-Fintype.card V)+1 ≤ (allPaths g u v).card := by
  classical
  let i := Fintype.equivFin E
  let j := Fintype.equivFin V
  let A := labelled i j g
  let H := addClosingEdge A (j u) (j v)
  have ne' := j.injective.ne ne
  have connection : Whole A := by
    have h : connectedOn A univ univ = true := (cut_relabel i j g univ).mpr (by simpa [Whole] using conn)
    simpa [Whole] using (cut_iff_vertex A univ).mp h
  have connH (U : Finset (Fin (Fintype.card V))) (z : Option V)
      (same : ∀ x : V, j x ∈ U ↔ alive z x) : connectedOn H univ U = true := by
    apply (cut_iff_vertex H U).mpr
    obtain ⟨⟨x,_,hx⟩,cc⟩ := closed z
    refine ⟨⟨j x,(same _).mpr hx⟩,?_⟩
    intro c h a ha b hb
    obtain ⟨a,rfl⟩ := j.surjective a
    obtain ⟨b,rfl⟩ := j.surjective b
    apply cc (c ∘ j) _ a ⟨mem_univ _,(same _).mp ha⟩ b ⟨mem_univ _,(same _).mp hb⟩
    intro e _ h₁ h₂
    cases e with
    | none => exact h 0 trivial ((same _).mpr h₁.2) ((same _).mpr h₂.2)
    | some e =>
      have eq : H (i e).succ = (j (g e).1,j (g e).2) := by simp [H,addClosingEdge,A]
      have hstep := h (i e).succ trivial
      rw [eq] at hstep
      exact hstep ((same _).mpr h₁.2) ((same _).mpr h₂.2)
  have ep : 0 < Fintype.card E := by
    by_contra! h
    have emp := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card E=0)
    have false := conn.2 (fun x => decide (x=u)) (fun e => isEmptyElim e) u trivial v trivial
    simp [ne.symm] at false
  have vertices : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u,v,ne⟩
  have block : isCyclicBlock H = true := by
    simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    right
    refine ⟨?_,?_⟩
    · intro e
      refine Fin.cases ne' (fun f => ?_) e
      obtain ⟨e,rfl⟩ := i.surjective f
      simpa [H,addClosingEdge,A] using j.injective.ne (nl e)
    · by_cases small : Fintype.card V = 2
      · exact Or.inl ⟨small,by omega⟩
      · refine Or.inr ⟨⟨by omega,connH univ none (by simp [alive])⟩,?_⟩
        intro w
        obtain ⟨v,rfl⟩ := j.surjective w
        exact connH _ (some v) (by simp [alive])
  have lower := augmented_block_path_count A (j u) (j v) block connection ne'
  let eqv : ↥(allPaths g u v) ≃ ↥(pathSets A (j u) (j v)) :=
    i.finsetCongr.subtypeEquiv (fun s => by
      change s ∈ allPaths g u v ↔ s.map i.toEmbedding ∈ pathSets A (j u) (j v)
      simp only [allPaths,pathSets,mem_filter,mem_univ,true_and,A,path_relabel])
  have eq := Fintype.card_congr eqv
  simp only [Fintype.card_coe] at eq
  exact eq ▸ lower

end DistinctCycleLengths.RigidApex
