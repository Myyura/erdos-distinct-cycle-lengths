module
public import DistinctCycleLengths.V2RawSpectra
public import DistinctCycleLengths.V2RawBasisSound

/-! The circuit decisions obtained from translated binary subcubes give
the mask list on the actual graph. A subcube can be checked separately;
its strict supersets combine by bitwise union. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis
open V2MaskGraph V2XorCatalogue

theorem words_map {m} (fs : List (Fin m × ℕ)) :
    words (fs.map (fun p => (p.1.val,p.2))) = span fs := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp [words,span,ih]

theorem column_map {m} (fs : List (Fin m × ℕ)) (e : ℕ) :
    column e (fs.map (fun p => (p.1.val,p.2))) = Columns.column e fs := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp [column,Columns.column,Columns.stack,ih]

theorem chosen_eq (ws : List ℕ) (t : ℕ) : chosen ws t = Columns.select ws t := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih => simp [chosen,Columns.select,ih]

theorem table_eq (a : Shape) (h : a.checked) : table a = Columns.table (a.generators h) := by
  have eq : (a.generators h).map (fun p => (p.1.val,p.2)) = a.basis := by
    simp only [Shape.generators,List.map_map,Function.comp_def]
    apply List.ext_getElem <;> simp
  unfold table Columns.table
  rw [← eq]
  exact List.map_congr_left (fun i _ => congrArg (Prod.mk i) (column_map _ i))

theorem required_eq (c a : ℕ) (tab : List (ℕ×ℕ)) :
    required c a tab = Columns.required c a tab := by
  induction tab with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨e,v⟩; simp [required,Columns.required,ih]

theorem extra_eq (a : ℕ) (tab : List (ℕ×ℕ)) : extra a tab = Columns.extra a tab := by
  induction tab with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨e,v⟩; simp [extra,Columns.extra,ih]

theorem union_eq (f : ℕ → ℕ) (ws : List ℕ) : union f ws = Columns.union f ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [union,Columns.union,ih]

theorem accept_eq (cap : ℕ) (tab : List (ℕ×ℕ)) (ws : List ℕ) :
    accept cap tab ws = Columns.acceptance cap tab ws := by
  have eq : strict cap tab = Columns.strict cap tab := by
    funext a; rw [strict,Columns.strict,required_eq,extra_eq]
  simp [accept,Columns.acceptance,eq,union_eq,extra_eq]

def Shape.fromTape (a : Shape) (h : a.checked) (unique : (a.basis.map Prod.fst).Nodup)
    (t : ℕ) (ht : a.tapeOK t) : Spectrum.Verified := by
  let A := a.spectrum h (a.masks t)
  have fs : (a.generators h).map (fun p => (p.1.val,p.2)) = a.basis := by
    simp only [Shape.generators,List.map_map,Function.comp_def]
    apply List.ext_getElem <;> simp
  refine Columns.tableVerified A (a.topology h _) t (a.distinct_chords h unique) ?_ ?_
  · change chosen (words a.basis) t = Columns.select (span (a.generators h)) t
    rw [←fs,words_map,chosen_eq]
  · have len : (span A.generators).length = 2^a.basis.length := by
      rw [span_length]
      simp [A,Shape.spectrum,Shape.generators]
    rw [len]
    exact (beq_iff_eq.mp ht).trans (by rw [accept_eq,table_eq a h])

end DistinctCycleLengths.RawBasis
