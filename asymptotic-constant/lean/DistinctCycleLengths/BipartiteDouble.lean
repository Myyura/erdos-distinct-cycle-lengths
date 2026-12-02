module
public import DistinctCycleLengths.SeedLabels

/-! Insert one fresh vertex on each edge. The resulting bipartite graph
has twice as many edges and retains the distinct-cycle-length property. -/
@[expose] public section
namespace DistinctCycleLengths
open Finset SimpleGraph Mesh Mesh.Subdivision
open scoped Classical

private abbrev ones (m : ℕ) := fun (_ : Fin m) => 1
private def side {m n} : Node (Fin n) (ones m) → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

private theorem halves_different {m n} (G : Edges m n) (e : Seg (ones m)) :
    side (segments G (ones m) e).1 ≠ side (segments G (ones m) e).2 := by
  rcases e with ⟨e,i⟩
  change Fin 2 at i
  fin_cases i <;> simp [left_point,right_point,point,side,ones]

private theorem halves_injective {m n} (G : Edges m n) (hl : ∀ e, (G e).1 ≠ (G e).2) :
    Function.Injective (edgeLabel (segments G (ones m))) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ eq
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;>
    simp [edgeLabel,left_point,right_point,point,ones] at eq ⊢
  all_goals grind

theorem doubled_graph {n} (H : SimpleGraph (Fin n)) (legal : DistinctLengths H) :
    ∃ B : SimpleGraph (Fin (n+edgeCount H)), B.IsBipartite ∧ DistinctLengths B ∧
      edgeCount B = 2*edgeCount H := by
  let G := labelsOf H
  let m := edgeCount H
  let d := ones m
  let T := unitGraph G d
  let E := Fintype.equivFin (Seg d)
  let V := Fintype.equivFin (Node (Fin n) d)
  have val (s) : T (E s) = (V (segments G d s).1,V (segments G d s).2) :=
    labelled_apply E V _ s
  let color := fun z => side (V.symm z)
  have proper (b) : color (T b).1 ≠ color (T b).2 := by
    obtain ⟨s,rfl⟩ := E.surjective b
    simpa [color,val] using halves_different G s
  have hl (b) : (T b).1 ≠ (T b).2 := fun eq => proper b (congrArg color eq)
  have hi : Function.Injective (edgeLabel T) := by
    intro a b eq
    obtain ⟨s,rfl⟩ := E.surjective a
    obtain ⟨t,rfl⟩ := E.surjective b
    apply congrArg E
    apply halves_injective G (labels_simple H).1
    simpa only [edgeLabel,val,Sym2.eq_iff,Equiv.apply_eq_iff_eq] using eq
  have bip : (simpleModel T).IsBipartite := by
    refine ⟨Coloring.mk color ?_⟩
    intro a b adj
    obtain ⟨e,h⟩ := (fromEdgeSet_adj _).mp adj |>.1
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact proper e
    · exact (proper e).symm
  have inj : Set.InjOn (fun c : Finset (Fin m) => ∑ e ∈ c, (d e+1)) ↑(cycles G) := by
    intro c hc b hb eq
    apply labels_distinct legal hc hb
    simp [d,ones] at eq
    omega
  obtain ⟨he,hd,_⟩ := subdivision_model G d hl hi inj
  have size : Fintype.card (Node (Fin n) d) = n+edgeCount H := by simp [d,ones,m]
  exact size ▸ (show ∃ B : SimpleGraph (Fin (Fintype.card (Node (Fin n) d))),
    B.IsBipartite ∧ DistinctLengths B ∧ edgeCount B = 2*edgeCount H from
    ⟨simpleModel T,bip,hd,by simpa [ones,d,m,Nat.mul_comm] using he⟩)

end DistinctCycleLengths
