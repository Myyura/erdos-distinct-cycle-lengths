module

public import DistinctCycleLengths.CutoffHistory
public import DistinctCycleLengths.CutoffExponential

/-! Measurable finite graph choices and clock weights for the cutoff law. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset BlockSplit MeasureTheory MetricFamily
open scoped Classical BigOperators ENNReal
noncomputable section
variable {m n : ℕ} (G : Edges m n) (k : ℕ)

def root (hn : 0 < n) (w : Fin m → ℝ) :=
  create G w univ univ (fun _ _ => ⟨mem_univ _,mem_univ _⟩) ⟨⟨0,hn⟩,mem_univ _⟩
def piecesAt (hn : 0 < n) (t : ℕ) (h : History m t) (w : Fin m → ℝ) :=
  state G k w (root G hn w) t h
def frozen (P : Finset (Piece G)) := P.filter (fun p => ¬active G k p)

theorem measurable_profit (p : Piece G) : Measurable (fun w => profit G w p) :=
  measurable_const.sub (measurable_lengthOn _)

private theorem constant_set {α : Type*} [MeasurableSpace α] (p : Prop) : MeasurableSet (fun _ : α => p) := by
  by_cases h : p
  · have eq : (fun _ : α => p) = (Set.univ : Set α) := Set.ext fun _ => (show p ↔ True from iff_true_intro h)
    exact eq ▸ MeasurableSet.univ
  · have eq : (fun _ : α => p) = (∅ : Set α) := Set.ext fun _ => (show p ↔ False from iff_false_intro h)
    exact eq ▸ MeasurableSet.empty

theorem measurable_create (p : Piece G) (A U) (ins : Inside G A U) (ne : U.Nonempty) :
    MeasurableSet {w | p ∈ create G w A U ins ne} := by
  change MeasurableSet {w | p ∈ (decomposeSet G A U ins ne).filter _}
  simp only [mem_filter,Set.ofPred_and]
  exact (constant_set (α := Fin m → ℝ) _).inter (measurableSet_le measurable_const (measurable_profit G p))

theorem measurable_pieces (hn : 0<n) (t : ℕ) (h : History m t) (p : Piece G) :
    MeasurableSet {w | p ∈ piecesAt G k hn t h w} := by
  induction t generalizing p with
  | zero => exact measurable_create G p _ _ _ _
  | succ t ih =>
    have children (a : Piece G) : MeasurableSet {w | p ∈ child G k w a (h 0)} := by
      by_cases ha : active G k a
      · simpa only [child,ha,ite_true] using measurable_create G p (surviving G a (h 0)) (verts G a) _ _
      · simp only [child,ha,ite_false]; exact constant_set (α := Fin m → ℝ) _
    have eq : {w | p ∈ piecesAt G k hn (t+1) h w} =
        ⋃ a : Piece G, {w | a ∈ piecesAt G k hn t (Fin.tail h) w} ∩ {w | p ∈ child G k w a (h 0)} := by
      ext w
      simp only [piecesAt,state,step,Set.mem_ofPred_eq,mem_biUnion,Set.mem_iUnion,Set.mem_inter_iff]
    rw [eq]
    exact MeasurableSet.iUnion fun a => (ih (Fin.tail h) a).inter (children a)

theorem measurable_historyMass (dt : ℝ) {t} (h : History m t) :
    Measurable (fun w : Fin m → ℝ => historyMass (survival dt w) h) := by
  unfold historyMass clockMass
  exact Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun e _ => by
    cases h i e <;> simp only [bern,Bool.false_eq_true,ite_false,ite_true,survival] <;> fun_prop

def rowWeight (hn : 0<n) (dt : ℝ) (t : ℕ) (w : Fin m → ℝ) (p : Piece G) : ℝ :=
  ∑ h : History m t, if p ∈ frozen G k (piecesAt G k hn t h w) then historyMass (survival dt w) h else 0

theorem measurable_rowWeight (hn : 0<n) (dt : ℝ) (t : ℕ) (p : Piece G) :
    Measurable (fun w => rowWeight G k hn dt t w p) := by
  unfold rowWeight
  apply Finset.measurable_fun_sum
  intro h _
  apply Measurable.ite _ (measurable_historyMass dt h) measurable_const
  simp only [frozen,mem_filter,Set.ofPred_and]
  exact (measurable_pieces G k hn t h p).inter (constant_set (α := Fin m → ℝ) _)

theorem history_pos {dt : ℝ} (dtpos : 0 ≤ dt) {w : Fin m → ℝ} (wp : ∀ e, 0 ≤ w e)
    {t : ℕ} (h : History m t) : 0 ≤ historyMass (survival dt w) h :=
  prod_nonneg fun _ _ => clock_nonneg (fun _ => (Real.exp_pos _).le)
    (fun e => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dtpos) (wp e))) _

theorem rowWeight_bounds (hn : 0<n) {dt : ℝ} (dp : 0 ≤ dt) (t) {w} (wp : ∀ e, 0 ≤ w e) (p : Piece G) :
    0 ≤ rowWeight G k hn dt t w p ∧ rowWeight G k hn dt t w p ≤ 1 := by
  refine ⟨sum_nonneg (fun h _ => by split <;> simp [history_pos dp wp h]),?_⟩
  calc
    _ ≤ ∑ h : History m t, historyMass (survival dt w) h := sum_le_sum fun h _ => by
      split <;> simp [history_pos dp wp h]
    _ = 1 := by simpa [expected] using expected_const (survival dt w) t 1

theorem root_valid (hn : 0<n) {w : Fin m → ℝ} (wp : ∀ e, 0 ≤ w e) :
    Separate G (root G hn w) ∧ (∀ p ∈ root G hn w, 0 ≤ profit G w p) ∧
      2*((m+1-n : ℕ):ℝ)-∑ e,w e ≤ ∑ p ∈ root G hn w, profit G w p := by
  obtain ⟨sp,inc,est⟩ := create_spec G w wp univ univ (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
    (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,mem_univ _⟩)
  exact ⟨sp,fun p hp => (inc p hp).2, by simpa [root] using est⟩

end
end DistinctCycleLengths.Mesh.Cutoff
