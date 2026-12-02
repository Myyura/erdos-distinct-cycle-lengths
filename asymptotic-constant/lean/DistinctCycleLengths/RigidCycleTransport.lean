module
public import DistinctCycleLengths.RigidAdjacent

/-! Changing edge orientations in a labelled graph preserves every cycle. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {E V A X : Type*} [DecidableEq V] [DecidableEq X]

theorem cycle_embedding (g : E → V × V) (h : A → X × X) (i : E ↪ A) (j : V ↪ X)
    (edges : ∀ e, SameEnds (TwoTrees.onEnds j (g e)) (h (i e)))
    {s : Finset E} (c : Cycle g s) : Cycle h (s.map i) := by
  have pair (e) : ((h (i e)).1=j (g e).1 ∧ (h (i e)).2=j (g e).2) ∨
      ((h (i e)).1=j (g e).2 ∧ (h (i e)).2=j (g e).1) := by
    rcases edges e with z|z
    · exact Or.inl ⟨(congrArg Prod.fst z).symm,(congrArg Prod.snd z).symm⟩
    · exact Or.inr ⟨(congrArg Prod.snd z).symm,(congrArg Prod.fst z).symm⟩
  refine ⟨⟨c.1.1.map,?_⟩,?_⟩
  · intro k al
    have real (e) (he : e ∈ s) : k (h (i e)).1=k (j (g e).1) ∧ k (j (g e).1)=k (j (g e).2) := by
      have a := al (i e) (mem_map_of_mem _ he)
      rcases pair e with ⟨p,q⟩|⟨p,q⟩
      · rw [p,q] at a; exact ⟨congrArg k p,a⟩
      · rw [p,q] at a; exact ⟨(congrArg k p).trans a,a.symm⟩
    rintro _ hx _ hy
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hy
    exact (real e he).1.trans ((c.1.2 (k ∘ j) (fun z hz => (real z hz).2) e he f hf).trans (real f hf).1.symm)
  · intro v
    have term (e) : ((if (h (i e)).1 = v then 1 else 0) + (if (h (i e)).2 = v then 1 else 0)) =
        ((if j (g e).1 = v then 1 else 0) + (if j (g e).2 = v then 1 else 0)) := by
      rcases pair e with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,add_comm]
    simp only [Mesh.Subdivision.degree,sum_map,term]
    by_cases ex : ∃ z, j z = v
    · obtain ⟨z,rfl⟩ := ex
      simpa only [Mesh.Subdivision.degree,j.injective.eq_iff] using c.2 z
    · push Not at ex
      simp [ex]

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

def actualCycles (G : SimpleGraph V) [Fintype G.edgeSet] :=
  univ.filter (Cycle (ends G))

def edgeEmbedding (v : V) : ApexLabels G v ↪ G.edgeSet :=
  ⟨originalEdge G v,(labels_bijective G v).1⟩

theorem actual_cycle {v : V} {s : Finset (ApexLabels G v)}
    (h : Cycle (skeleton (Deleted G v) (apexSite G v)) s) :
    s.map (edgeEmbedding (G := G) v) ∈ actualCycles G := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,cycle_embedding _ _ _ (vertexLabel v).toEmbedding (fun e => ?_) h⟩
  have eq := skeleton_incidence G v e
  have z : s((ends G (originalEdge G v e)).1,(ends G (originalEdge G v e)).2) =
      (originalEdge G v e).val := (originalEdge G v e).val.out_eq
  exact Sym2.mk_eq_mk_iff.mp (eq.trans z.symm)

theorem adjacent_actual (h : VertexConnectivity G 3) (v : V) (i j : G.neighborSet v) (ne : i ≠ j) :
    rank G - G.degree v + 2 ≤ ((cyclePairs (ends G) (originalEdge G v (.inr i))
      (originalEdge G v (.inr j))).card : ℤ) := by
  let A := cyclePairs (skeleton (Deleted G v) (apexSite G v)) (.inr i) (.inr j)
  let B := cyclePairs (ends G) (originalEdge G v (.inr i)) (originalEdge G v (.inr j))
  let code (s : ↥A) : ↥B := ⟨s.val.map (edgeEmbedding v),by
    have hs := s.property
    simp only [A,B,cyclePairs,mem_filter,mem_univ,true_and] at hs ⊢
    exact ⟨(mem_filter.mp (actual_cycle hs.1)).2,mem_map_of_mem _ hs.2.1,mem_map_of_mem _ hs.2.2⟩⟩
  have inj : Function.Injective code := fun x y eq => Subtype.ext (map_injective _ (congrArg Subtype.val eq))
  have hc := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe] at hc
  exact (adjacent_cycle_count G h v i j ne).trans (by exact_mod_cast hc)

end DistinctCycleLengths.RigidApex
