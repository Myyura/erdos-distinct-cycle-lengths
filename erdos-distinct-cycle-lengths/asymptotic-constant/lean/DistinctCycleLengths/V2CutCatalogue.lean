module
public import DistinctCycleLengths.EvenCircuits
public import DistinctCycleLengths.MeshSubdivisionRows

/-! Reconstruct a cycle from its edges outside a spanning tree. Every tree
edge is isolated by a prescribed cut of vertices. This gives an exhaustive
catalogue with one candidate for each subset of the chords. -/
@[expose] public section
namespace DistinctCycleLengths.V2CutCatalogue
open Finset Mesh Mesh.EarCount Mesh.Subdivision
variable {m n : ℕ}

def crosses (G : Edges m n) (A : Finset (Fin n)) (e : Fin m) : Bool :=
  decide ((G e).1 ∈ A) != decide ((G e).2 ∈ A)

def isolates (G : Edges m n) (tree : Finset (Fin m)) (side : Fin m → Finset (Fin n)) : Prop :=
  ∀ e ∈ tree, ∀ f ∈ tree, crosses G (side e) f = true ↔ e = f

instance (G : Edges m n) (tree : Finset (Fin m)) (side : Fin m → Finset (Fin n)) :
    Decidable (isolates G tree side) := by unfold isolates; infer_instance

def recover (G : Edges m n) (tree : Finset (Fin m)) (side : Fin m → Finset (Fin n))
    (q : Finset (Fin m)) :=
  q ∪ tree.filter (fun e => (q.filter (fun f => crosses G (side e) f)).card % 2 = 1)

private theorem cut_even (G : Edges m n) (S : Finset (Fin m)) (even : Circulation G S)
    (A : Finset (Fin n)) : Even (S.filter (fun f => crosses G A f)).card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  have h := even (fun v => if v ∈ A then 1 else 0)
  rw [← h]
  unfold moment
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases a : (G e).1 ∈ A <;> by_cases b : (G e).2 ∈ A <;> simp [crosses,a,b,ZModModule.add_self]

theorem reconstruct (G : Edges m n) (tree : Finset (Fin m)) (side : Fin m → Finset (Fin n))
    (cuts : isolates G tree side) (S : Finset (Fin m)) (even : Circulation G S) :
    recover G tree side (S \ tree) = S := by
  ext e
  by_cases et : e ∈ tree
  · have eqn : S.filter (fun f => crosses G (side e) f) =
        ((S \ tree).filter (fun f => crosses G (side e) f)) ∪ (if e ∈ S then {e} else ∅) := by
      ext f
      by_cases ft : f ∈ tree
      · have iso := cuts e et f ft
        by_cases eqf : f = e
        · subst f
          by_cases fs : e ∈ S <;> simp [et,fs,iso.mpr rfl]
        · have off : crosses G (side e) f = false := Bool.eq_false_iff.mpr (fun h => eqf (iso.mp h).symm)
          by_cases fs : e ∈ S <;> simp [ft,fs,off,eqf]
      · by_cases fs : e ∈ S
        · have diff : f ≠ e := fun eq => ft (eq ▸ et)
          simp [ft,fs,diff]
        · simp [ft,fs]
    have parity := cut_even G S even (side e)
    rw [eqn] at parity
    by_cases se : e ∈ S
    · have fresh : e ∉ (S \ tree).filter (fun f => crosses G (side e) f) := by simp [et]
      have p : Even ((S \ tree).filter (fun f => crosses G (side e) f)).card.succ := by
        simpa only [ite_eq_left se, union_singleton, card_insert_of_notMem fresh] using parity
      obtain ⟨k,hk⟩ := p
      simp [recover, et,se]
      omega
    · have p : Even ((S \ tree).filter (fun f => crosses G (side e) f)).card := by
        simpa only [ite_eq_right se, union_empty] using parity
      obtain ⟨k,hk⟩ := p
      simp [recover, et,se]
      omega
  · simp [recover,et]

/-- The graph-theoretic cycle set can be checked using only the chord
subsets. Connectivity and valence are tested on the reconstructed graph. -/
theorem exhaustive (G : Edges m n) (tree : Finset (Fin m)) (side : Fin m → Finset (Fin n))
    (cuts : isolates G tree side) :
    Mesh.cycles G = (((univ \ tree).powerset.image (recover G tree side)).filter
      (fun s => Mesh.isCycleSet G s)) := by
  ext s
  constructor
  · intro hs
    have circ := (circuit_iff.mpr ((mem_cycles_iff G s).mp hs)).2.1
    refine mem_filter.mpr ⟨mem_image.mpr ⟨s \ tree,mem_powerset.mpr ?_,
      reconstruct G tree side cuts s circ⟩, (mem_filter.mp hs).2⟩
    intro e he
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩
  · intro hs
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩

end DistinctCycleLengths.V2CutCatalogue
