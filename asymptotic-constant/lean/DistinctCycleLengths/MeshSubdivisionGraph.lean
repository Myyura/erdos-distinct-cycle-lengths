module

public import DistinctCycleLengths.MeshSubdivisionBasic

/-! Degree, connectivity and cycle correspondence for path subdivision. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Subdivision
variable {E V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem start_internal (G : E → V × V) (d : E → ℕ) (s : Seg d)
    (e : E) (j : Fin (d e)) : (segments G d s).1 = .inr ⟨e,j⟩ ↔ s = ⟨e,j.succ⟩ := by
  obtain ⟨f,i⟩ := s
  induction i using Fin.cases with
  | zero => simp [segments]; rintro rfl; simp; exact (Fin.succ_ne_zero j).symm
  | succ i =>
    simp only [segments, Fin.cases_succ, Sum.inr.injEq]
    constructor <;> intro h
    · cases h; rfl
    · obtain rfl := congrArg Sigma.fst h
      simpa using h

omit [DecidableEq V] in
private theorem end_internal (G : E → V × V) (d : E → ℕ) (s : Seg d)
    (e : E) (j : Fin (d e)) : (segments G d s).2 = .inr ⟨e,j⟩ ↔ s = ⟨e,j.castSucc⟩ := by
  obtain ⟨f,i⟩ := s
  induction i using Fin.lastCases with
  | last => simp [segments]; rintro rfl; simp; exact (Fin.castSucc_ne_last j).symm
  | cast i =>
    simp only [segments, Fin.lastCases_castSucc, Sum.inr.injEq]
    constructor <;> intro h
    · cases h; rfl
    · obtain rfl := congrArg Sigma.fst h
      simpa using h

variable [DecidableEq E]

theorem degree_interior (G : E → V × V) (d : E → ℕ) (S : Finset (Seg d))
    (e : E) (j : Fin (d e)) :
    degree (segments G d) S (.inr ⟨e,j⟩) =
      (if (⟨e,j.succ⟩ : Seg d) ∈ S then 1 else 0) +
      (if (⟨e,j.castSucc⟩ : Seg d) ∈ S then 1 else 0) := by
  simp [degree, start_internal, end_internal, Finset.sum_add_distrib]

/-- At each private internal vertex of a cycle, consecutive segments of
one path are either both present or both absent. -/
theorem all_segments (G : E → V × V) (d : E → ℕ) {S : Finset (Seg d)}
    (h : ∀ v, degree (segments G d) S v = 0 ∨ degree (segments G d) S v = 2)
    (e : E) (i : Fin (d e + 1)) : (⟨e,i⟩ : Seg d) ∈ S ↔ (⟨e,0⟩ : Seg d) ∈ S := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    specialize h (.inr ⟨e,j⟩)
    rw [degree_interior] at h
    rw [← ih]
    split at h <;> split at h <;> simp_all

variable [Fintype E]

def project (d : E → ℕ) (S : Finset (Seg d)) : Finset E :=
  Finset.univ.filter (fun e => (⟨e,0⟩ : Seg d) ∈ S)

@[simp] theorem project_lift (d : E → ℕ) (T : Finset E) : project d (lift d T) = T := by
  ext e; simp [project]

theorem lift_project (G : E → V × V) (d : E → ℕ) {S : Finset (Seg d)}
    (h : Cycle (segments G d) S) : lift d (project d S) = S := by
  ext ⟨e,i⟩
  simpa [project] using (all_segments G d h.2 e i).symm

omit [Fintype E] in
theorem degree_original (G : E → V × V) (d : E → ℕ) (T : Finset E) (v : V) :
    degree (segments G d) (lift d T) (.inl v) = degree G T v := by
  unfold degree lift
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [segments]
  · rw [Fin.sum_univ_castSucc]
    simp [segments]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem first_colour (G : E → V × V) (d : E → ℕ) (T : Finset E)
    (c : Node V d → Bool) (align : ∀ s ∈ lift d T, c (segments G d s).1 = c (segments G d s).2)
    (e : E) (he : e ∈ T) (i : Fin (d e+1)) :
    c (segments G d ⟨e,i⟩).1 = c (.inl (G e).1) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h := align ⟨e,j.castSucc⟩ (by simpa using he)
    exact (show c (segments G d ⟨e,j.succ⟩).1 = c (segments G d ⟨e,j.castSucc⟩).2 by
      simp [segments]).trans (h.symm.trans ih)

private def extendColour (G : E → V × V) (d : E → ℕ) (c : V → Bool) : Node V d → Bool :=
  Sum.elim c (fun j => c (G j.1).1)

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem lift_aligned (G : E → V × V) (d : E → ℕ) {T : Finset E} {c : V → Bool}
    (align : ∀ e ∈ T, c (G e).1 = c (G e).2) (s : Seg d) (hs : s ∈ lift d T) :
    extendColour G d c (segments G d s).1 = extendColour G d c (segments G d s).2 := by
  obtain ⟨e,i⟩ := s
  have he : e ∈ T := (mem_lift ..).mp hs
  have leftSide : extendColour G d c (segments G d ⟨e,i⟩).1 = c (G e).1 := by
    cases i using Fin.cases <;> simp [segments,extendColour]
  rw [leftSide]
  cases i using Fin.lastCases <;> simp [segments,extendColour,align e he]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem connected_lift_iff (G : E → V × V) (d : E → ℕ) (T : Finset E) :
    ColorConnected (segments G d) (lift d T) ↔ ColorConnected G T := by
  constructor
  · rintro ⟨⟨s,hs⟩,h⟩
    refine ⟨⟨s.1,(mem_lift ..).mp hs⟩, ?_⟩
    intro c a e he f hf
    exact h (extendColour G d c) (lift_aligned G d a)
      ⟨e,0⟩ ((mem_lift ..).mpr he) ⟨f,0⟩ ((mem_lift ..).mpr hf)
  · rintro ⟨⟨s,hs⟩,h⟩
    refine ⟨⟨⟨s,0⟩,(mem_lift ..).mpr hs⟩, ?_⟩
    intro c a t ht u hu
    have ca := first_colour G d T c a
    have orig : ∀ e ∈ T, c (.inl (G e).1) = c (.inl (G e).2) := by
      intro e he
      have q := (ca e he (Fin.last _)).symm.trans (a ⟨e,Fin.last _⟩ ((mem_lift ..).mpr he))
      simpa [segments] using q
    exact (ca _ ((mem_lift ..).mp ht) t.2).trans
      ((h (fun v => c (.inl v)) orig _ ((mem_lift ..).mp ht) _ ((mem_lift ..).mp hu)).trans
        (ca _ ((mem_lift ..).mp hu) u.2).symm)

omit [Fintype E] in
theorem cycle_lift_iff (G : E → V × V) (d : E → ℕ) (T : Finset E) :
    Cycle (segments G d) (lift d T) ↔ Cycle G T := by
  constructor
  · intro h
    refine ⟨(connected_lift_iff ..).mp h.1,fun v => ?_⟩
    simpa only [degree_original] using h.2 (.inl v)
  · intro h
    refine ⟨(connected_lift_iff ..).mpr h.1,?_⟩
    rintro (v|⟨e,j⟩)
    · simpa only [degree_original] using h.2 v
    · by_cases he : e ∈ T <;> simp [degree_interior,he]

/-- The inverse to replacing selected edges by all segments of their
paths keeps the first segment of each old edge. -/
def cycleEquiv (G : E → V × V) (d : E → ℕ) :
    {T : Finset E // Cycle G T} ≃ {S : Finset (Seg d) // Cycle (segments G d) S} where
  toFun T := ⟨lift d T.1, (cycle_lift_iff ..).mpr T.2⟩
  invFun S := ⟨project d S.1, (cycle_lift_iff G d _).mp (by rw [lift_project G d S.2]; exact S.2)⟩
  left_inv T := Subtype.ext (project_lift d T.1)
  right_inv S := Subtype.ext (lift_project G d S.2)

end DistinctCycleLengths.Mesh.Subdivision
