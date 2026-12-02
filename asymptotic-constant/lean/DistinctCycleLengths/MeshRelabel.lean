module

public import DistinctCycleLengths.MeshSubdivisionBasic

/-! The LP tests connectivity by cuts of a finite vertex set. Relate that
test to the edge-induced colour test used for subdivision, and transport
finite edge and vertex labels without changing cycle sets or lengths. -/

@[expose] public section

namespace DistinctCycleLengths.Mesh.Subdivision

open Finset
open scoped BigOperators

variable {m n : ℕ}

private theorem endpoint_mem (G : Edges m n) {s : Finset (Fin m)} {e} (he : e ∈ s) :
    (G e).1 ∈ support G s ∧ (G e).2 ∈ support G s :=
  ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩

private theorem support_witness (G : Edges m n) {s : Finset (Fin m)} {v}
    (hv : v ∈ support G s) : ∃ e ∈ s, (G e).1 = v ∨ (G e).2 = v := by
  rcases mem_union.mp hv with h | h
  · obtain ⟨e, he, eq⟩ := mem_image.mp h
    exact ⟨e,he,Or.inl eq⟩
  · obtain ⟨e, he, eq⟩ := mem_image.mp h
    exact ⟨e,he,Or.inr eq⟩

theorem supported_connected (G : Edges m n) (s : Finset (Fin m)) :
    connectedOn G s (support G s) = true ↔ ColorConnected G s := by
  classical
  rw [connectedOn, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v,hv⟩,cuts⟩
    obtain ⟨e,he,-⟩ := support_witness G hv
    refine ⟨⟨e,he⟩,?_⟩
    intro c align x hx y hy
    by_contra hxy
    let A := univ.filter (fun v => c v = c (G x).1)
    have inside : (support G s ∩ A).Nonempty :=
      ⟨(G x).1, mem_inter.mpr ⟨(endpoint_mem G hx).1, by simp [A]⟩⟩
    have outside : (support G s \ A).Nonempty :=
      ⟨(G y).1, mem_sdiff.mpr ⟨(endpoint_mem G hy).1, by simp [A, Ne.symm hxy]⟩⟩
    obtain ⟨z,hz,_,_,cross⟩ := cuts A inside outside
    simp [A,align z hz] at cross
  · rintro ⟨⟨e,he⟩,conn⟩
    refine ⟨⟨(G e).1,(endpoint_mem G he).1⟩,?_⟩
    rintro A ⟨v,hv⟩ ⟨w,hw⟩
    obtain ⟨vS,vA⟩ := mem_inter.mp hv
    obtain ⟨wS,wA⟩ := mem_sdiff.mp hw
    by_contra hn
    let c (v : Fin n) := decide (v ∈ A)
    have aligned (z) (hz : z ∈ s) : c (G z).1 = c (G z).2 := by
      by_contra hh
      apply hn
      refine ⟨z,hz,(endpoint_mem G hz).1,(endpoint_mem G hz).2,?_⟩
      dsimp [c] at hh
      by_cases h₁ : (G z).1 ∈ A <;> by_cases h₂ : (G z).2 ∈ A <;> simp_all
    have color (u : Fin n) (hu : u ∈ support G s) : c u = c (G e).1 := by
      obtain ⟨z,hz,hzv|hzv⟩ := support_witness G hu
      · exact hzv ▸ conn c aligned z hz e he
      · exact hzv ▸ (aligned z hz).symm.trans (conn c aligned z hz e he)
    have h := (color v vS).trans (color w wS).symm
    simp [c,vA,wA] at h

theorem support_degree (G : Edges m n) (s : Finset (Fin m)) (v : Fin n) :
    v ∈ support G s ↔ 0 < degree G s v := by
  classical
  constructor
  · intro hs
    obtain ⟨e,he,hit⟩ := support_witness G hs
    calc
      0 < ((if (G e).1 = v then 1 else 0) + (if (G e).2 = v then 1 else 0) : ℕ) := by
        rcases hit with hh | hh <;> simp [hh]
      _ ≤ degree G s v := single_le_sum (f := fun i => ((if (G i).1 = v then 1 else 0) + (if (G i).2 = v then 1 else 0) : ℕ)) (fun _ _ => Nat.zero_le _) he
  · contrapose!
    intro h
    have z (e) (he : e ∈ s) : (G e).1 ≠ v ∧ (G e).2 ≠ v :=
      ⟨fun eq => h (eq ▸ (endpoint_mem G he).1), fun eq => h (eq ▸ (endpoint_mem G he).2)⟩
    simpa [degree] using z

theorem cycleSet_iff (G : Edges m n) (s : Finset (Fin m)) :
    isCycleSet G s = true ↔ Cycle G s := by
  rw [isCycleSet, Bool.and_eq_true, decide_eq_true_eq, supported_connected]
  change (_ ∧ ∀ v ∈ support G s, degree G s v = 2) ↔ _ ∧ _
  refine and_congr_right fun _ => ⟨fun h v => ?_, fun h v hv => ?_⟩
  · by_cases hv : v ∈ support G s
    · exact Or.inr (h v hv)
    · exact Or.inl (Nat.eq_zero_of_not_pos (fun hp => hv ((support_degree ..).mpr hp)))
  · rcases h v with h0 | h2
    · have hpos := (support_degree ..).mp hv
      omega
    · exact h2

section Labels

variable {E V : Type*} [DecidableEq V] (e : E ≃ Fin m) (v : V ≃ Fin n)

/-- Assign consecutive vertex and edge labels to an abstract finite graph. -/
def labelled (G : E → V × V) : Edges m n := fun i =>
  (v (G (e.symm i)).1, v (G (e.symm i)).2)

omit [DecidableEq V] in
@[simp] theorem labelled_apply (G : E → V × V) (a : E) :
    labelled e v G (e a) = (v (G a).1, v (G a).2) := by simp [labelled]

theorem labelled_degree (G : E → V × V) (s : Finset E) (a : V) :
    degree (labelled e v G) (s.map e.toEmbedding) (v a) = degree G s a := by
  simp [degree]

omit [DecidableEq V] in
theorem labelled_connected (G : E → V × V) (s : Finset E) :
    ColorConnected (labelled e v G) (s.map e.toEmbedding) ↔ ColorConnected G s := by
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨by simpa using ne, ?_⟩
    intro c a i hi j hj
    have a' (z) (hz : z ∈ s.map e.toEmbedding) :
        c (v.symm ((labelled e v G z).1)) = c (v.symm ((labelled e v G z).2)) := by
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      simpa [labelled] using a w hw
    simpa [labelled] using h (fun z => c (v.symm z)) a' (e i) (mem_map_of_mem _ hi)
      (e j) (mem_map_of_mem _ hj)
  · rintro ⟨ne,h⟩
    refine ⟨by simpa using ne, ?_⟩
    intro c a i hi j hj
    obtain ⟨i,hi₀,rfl⟩ := mem_map.mp hi
    obtain ⟨j,hj₀,rfl⟩ := mem_map.mp hj
    have a' (z) (hz : z ∈ s) : c (v (G z).1) = c (v (G z).2) := by
      simpa [labelled] using a (e z) (mem_map_of_mem _ hz)
    simpa [labelled] using h (fun z => c (v z)) a' i hi₀ j hj₀

theorem labelled_cycle (G : E → V × V) (s : Finset E) :
    isCycleSet (labelled e v G) (s.map e.toEmbedding) = true ↔ Cycle G s := by
  rw [cycleSet_iff, Cycle, labelled_connected]
  refine and_congr_right fun _ => ⟨fun h a => ?_, fun h a => ?_⟩
  · simpa only [labelled_degree] using h (v a)
  · obtain ⟨z,rfl⟩ := v.surjective a
    simpa only [labelled_degree] using h z

end Labels

end DistinctCycleLengths.Mesh.Subdivision
