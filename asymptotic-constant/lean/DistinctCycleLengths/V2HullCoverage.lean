module
public import DistinctCycleLengths.V2CertifiedHull
public import DistinctCycleLengths.V2PriceArea

/-! The finite rational hull pays each ordinary word at every real length. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
noncomputable section

def lines : List QPoint := (List.range grid.length).map vertex

theorem member_le {ps : List QPoint} {p : QPoint} (hp : p ∈ ps) (t : ℝ) :
    atLength p t ≤ hullPrice ps t := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with h|h
    · subst p; exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem exponential_le (ps : List QPoint) (t : ℝ) : exponential t ≤ hullPrice ps t := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih.trans (le_max_right ..)

theorem point_covered {ns : List ℕ} (h : ns ∈ catalogue) (t : ℝ) :
    atLength (pointOf ns) t ≤ hullPrice lines t := by
  rw [←exhaustive,List.mem_map] at h
  obtain ⟨⟨rs,i⟩,hm,he⟩ := h
  change rs=ns at he
  subst rs
  have ok := List.all_eq_true.mp all_valid _ hm
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hi',hc⟩ := ok
  apply (below_chord hc t).trans
  apply max_le
  · exact member_le (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩) _
  · exact member_le (List.mem_map.mpr ⟨i+1,List.mem_range.mpr hi',rfl⟩) _

theorem ordinary_word_paid (is : List (Fin 5)) (t : ℝ) :
    let m := mean probability (wordLabel true is) (wordLabel false is)
    m.height-m.weight*t ≤ hullPrice lines t := by
  rcases ordinary_coverage is with ⟨ns,hm,eq⟩ | h
  · simp only [eq,point_exact]
    exact point_covered hm t
  · exact (h t).trans (exponential_le lines t)

end
end DistinctCycleLengths.V2.TwoState.Hull
