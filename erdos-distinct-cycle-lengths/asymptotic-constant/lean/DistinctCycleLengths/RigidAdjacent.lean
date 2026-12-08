module
public import DistinctCycleLengths.RigidPathCount

/-! Adjacent edges at a vertex of a 3-connected simple graph lie on at
least rank(F) - degree(v) + 2 cycles. Edges of the apex skeleton are
original edge labels via the bijection and incidence lemma in RigidReduction. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {V I : Type*} [DecidableEq V] [DecidableEq I] (Y : SimpleGraph V) (site : I → V)
variable {s : Finset Y.edgeSet} {i j : I}

private theorem has_end {u v : V} (p : PathSet (ends Y) u v s) :
    ∃ e ∈ s, (ends Y e).1 = u ∨ (ends Y e).2 = u := by
  by_contra! h
  have zero : degree (ends Y) s u = 0 := by
    exact sum_eq_zero (fun e he => by simp [(h e he).1,(h e he).2])
  have h := p.2.1
  omega

omit [DecidableEq I] in
private theorem skeleton_degree (s : Finset Y.edgeSet) (t : Finset I) (w : V) :
    degree (skeleton Y site) (s.disjSum t) (some w) =
      degree (ends Y) s w + ∑ k ∈ t, (if site k=w then 1 else 0) := by
  simp [Mesh.Subdivision.degree,sum_disjSum,skeleton,TwoTrees.onEnds]

theorem close_spokes (ne : site i ≠ site j) (p : PathSet (ends Y) (site i) (site j) s) :
    Cycle (skeleton Y site) (s.disjSum {i,j}) := by
  have hij : i≠j := fun eq => ne (congrArg site eq)
  refine ⟨⟨⟨.inr i,by simp⟩,?_⟩,?_⟩
  · intro c align
    have al (e) (he : e ∈ s) : c (some (ends Y e).1) = c (some (ends Y e).2) :=
      align (.inl e) (by simpa using he)
    have marked (k) (hk : k = i ∨ k = j) : c (some (site k)) = c none :=
      align (.inr k) (by simpa using hk)
    obtain ⟨a,ha,atA⟩ := has_end Y p
    have same : c (some (ends Y a).1) = c none := by
      rcases atA with eq|eq
      · rw [eq]; exact marked i (Or.inl rfl)
      · rw [al a ha,eq]; exact marked i (Or.inl rfl)
    have all (e) (he : e ∈ s.disjSum {i,j}) : c (skeleton Y site e).1 = c none := by
      rcases e with e|k
      · exact (p.1.2 (fun z => c (some z)) al e (by simpa using he) a ha).trans same
      · exact marked k (by simpa using he)
    exact fun e he f hf => (all e he).trans (all f hf).symm
  · rintro (_|w)
    · right; simp [Mesh.Subdivision.degree,skeleton,sum_disjSum,TwoTrees.onEnds,hij]
    · rw [skeleton_degree,sum_insert (by simpa using hij),sum_singleton]
      by_cases hi : w = site i
      · subst w; simp [p.2.1,ne.symm]
      by_cases hj : w = site j
      · subst w; simp [p.2.2.1,ne]
      · simpa [Ne.symm hi,Ne.symm hj] using p.2.2.2 w hi hj

variable [Fintype V] [Fintype I] [DecidableRel Y.Adj]

def cyclePairs {E X : Type*} [Fintype E] [DecidableEq X] (g : E → X × X) (e f : E) :=
  univ.filter (fun s : Finset E => Cycle g s ∧ e ∈ s ∧ f ∈ s)

theorem two_spoke_count (h : VertexConnectivity Y 2) (ne : site i ≠ site j) :
    Y.edgeFinset.card + 1 - Fintype.card V + 1 ≤
      (cyclePairs (skeleton Y site) (.inr i) (.inr j)).card := by
  classical
  let P := univ.filter (PathSet (ends Y) (site i) (site j))
  let C := cyclePairs (skeleton Y site) (.inr i) (.inr j)
  let f (p : ↥P) : ↥C := ⟨p.val.disjSum {i,j},by
    simp only [C,cyclePairs,mem_filter,mem_univ,true_and]
    exact ⟨close_spokes Y site ne (mem_filter.mp p.property).2,by simp,by simp⟩⟩
  have inj : Function.Injective f := fun x y eq => Subtype.ext (by
    simpa [f] using congrArg (fun a : ↥C => a.val.toLeft) eq)
  have cnt := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at cnt
  exact (simple_paths_lower Y h ne).trans cnt

/-- The stronger adjacent-edge estimate used in the first paragraph of Lemma 4.1.
It holds for every vertex of the original 3-connected simple graph. -/
theorem adjacent_cycle_count (G : SimpleGraph V) [DecidableRel G.Adj] (h : VertexConnectivity G 3)
    (v : V) (i j : G.neighborSet v) (hne : i ≠ j) :
    rank G - G.degree v + 2 ≤
      ((cyclePairs (skeleton (Deleted G v) (apexSite G v)) (.inr i) (.inr j)).card : ℤ) := by
  have ne : apexSite G v i ≠ apexSite G v j :=
    fun eq => hne (Subtype.ext (congrArg (fun x : Off v => x.val) eq))
  have hY := vertexConnectivity_delete (k := 2) G h v
  have hc := two_spoke_count (Deleted G v) (apexSite G v) hY ne
  have hr := rank_delete G v
  change rank (Deleted G v) = rank G - G.degree v + 1 at hr
  unfold rank at hr ⊢
  omega

end DistinctCycleLengths.RigidApex
