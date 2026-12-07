module
public import DistinctCycleLengths.V2MixedLabels

/-! Finite distributions of labels on a physical cycle. Bilinearity lets
independent draws across a cut be averaged before gluing. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
noncomputable section

def blend (u : ℝ) (x y : Pair) : Pair := fun s => mean u (x s) (y s)
def zeroPair : Pair := fun _ => ⟨0,0⟩
def seriesPair : Pair := fun _ => seriesLabel
def pairJoin (c h : ℝ) (x y : Pair) : Pair := fun s => join c h (x s) (y s)

inductive Mixture (A : Pair → Prop) : Pair → Prop where
  | pure {x} (h : A x) : Mixture A x
  | mix {u x y} (hu : 0 ≤ u) (hv : u ≤ 1) (l : Mixture A x) (r : Mixture A y) :
    Mixture A (blend u x y)

def Atom (x : Pair) := x = zeroPair ∨ Generated x
def AtomWithSeries (x : Pair) := x = seriesPair ∨ Atom x

theorem join_left (c h u : ℝ) (x y z : Pair) :
    pairJoin c h (blend u x y) z = blend u (pairJoin c h x z) (pairJoin c h y z) := by
  funext s
  simp only [pairJoin,blend,mean,join,Label.mk.injEq]
  constructor <;> ring

theorem join_right (c h u : ℝ) (x y z : Pair) :
    pairJoin c h x (blend u y z) = blend u (pairJoin c h x y) (pairJoin c h x z) := by
  funext s
  simp only [pairJoin,blend,mean,join,Label.mk.injEq]
  constructor <;> ring

theorem join_mixtures {A B F : Pair → Prop} {x y : Pair} {c h : ℝ}
    (combine : ∀ x y, A x → B y → F (pairJoin c h x y))
    (hx : Mixture A x) (hy : Mixture B y) : Mixture F (pairJoin c h x y) := by
  induction hx with
  | pure px =>
    induction hy with
    | pure py => exact .pure (combine _ _ px py)
    | mix hu hv _ _ il ir => rw [join_right]; exact .mix hu hv il ir
  | mix hu hv _ _ il ir => rw [join_left]; exact .mix hu hv il ir

private theorem zero_join (c h : ℝ) (x : Pair) :
    pairJoin c h zeroPair x = zeroPair ∧ pairJoin c h x zeroPair = zeroPair := by
  constructor <;> funext s <;> simp [pairJoin,zeroPair,join]

theorem star_mixtures {x y : Pair} (hx : Mixture Atom x) (hy : Mixture Atom y) :
    Mixture Atom (pairJoin 2 (16/3) x y) := by
  apply join_mixtures _ hx hy
  rintro a b (rfl|ha) (rfl|hb)
  · exact Or.inl (zero_join ..).1
  · exact Or.inl (zero_join ..).1
  · exact Or.inl (zero_join ..).2
  · exact Or.inr (generated_product ha hb)

theorem two_sum_mixtures {x y : Pair} (hx : Mixture AtomWithSeries x) (hy : Mixture AtomWithSeries y) :
    Mixture AtomWithSeries (pairJoin 1 2 x y) := by
  apply join_mixtures _ hx hy
  intro a b ha hb
  have series (u : Pair) : pairJoin 1 2 seriesPair u = u ∧ pairJoin 1 2 u seriesPair = u := by
    constructor <;> funext s <;> cases e : u s <;> simp [pairJoin,seriesPair,seriesLabel,join,e]
    all_goals ring
  rcases ha with rfl|(rfl|ha)
  · rw [(series b).1]; exact hb
  · exact Or.inr (Or.inl (zero_join ..).1)
  · rcases hb with rfl|(rfl|hb)
    · rw [(series a).2]; exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl (zero_join ..).2)
    · exact Or.inr (Or.inr (generated_two_sum ha hb))

def meanLine (x : Pair) (t : ℝ) :=
  let m := mean probability (x true) (x false)
  m.height-m.weight*t

theorem mixture_paid {x : Pair} (hx : Mixture AtomWithSeries x) (t : ℝ) :
    meanLine x t ≤ hullPrice lines t := by
  induction hx with
  | pure h =>
    rcases h with rfl|(rfl|h)
    · have bound := series_paid t
      unfold meanLine mean seriesPair
      convert bound using 1; ring
    · simp only [meanLine,mean,zeroPair,mul_zero,zero_add,zero_mul,sub_zero]
      exact (exp_pos' t).le.trans (exponential_le lines t)
    · exact generated_paid h t
  | @mix u x y hu hv _ _ il ir =>
    have eq : meanLine (blend u x y) t = u*meanLine x t+(1-u)*meanLine y t := by
      unfold meanLine blend mean; ring
    rw [eq]
    linarith only [add_le_add (mul_le_mul_of_nonneg_left il hu)
      (mul_le_mul_of_nonneg_left ir (sub_nonneg.mpr hv))]

end
end DistinctCycleLengths.V2.TwoState.Hull
