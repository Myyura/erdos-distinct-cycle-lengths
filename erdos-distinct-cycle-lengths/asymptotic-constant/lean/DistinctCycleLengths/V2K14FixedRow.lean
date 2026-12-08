module
public import DistinctCycleLengths.V2AffineRows

/-! Affine and dilational rows of the fixed K14 layer. The first edges
form a rooted spanning tree in breadth-first order. The remaining edges
retain their separate labels, including all parallel copies. The two
length numerators in each edge use a common denominator for that row. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset MeasureTheory MetricFamily Mesh
open scoped Classical ENNReal

structure AffineRow where
  sourceIndex : ℕ
  massNum : ℕ
  massDen : ℕ
  edgeDen : ℕ
  tree : List (ℕ × (ℕ × ℕ))
  other : List ((ℕ × ℕ) × (ℕ × ℕ))

namespace AffineRow

def weights (r : AffineRow) := r.tree.map Prod.snd ++ r.other.map Prod.snd
def edges (r : AffineRow) := r.weights.length
def vertices (r : AffineRow) := r.tree.length+1

theorem edges_eq (r : AffineRow) : r.edges = r.tree.length+r.other.length := by simp [edges,weights]

def graph (r : AffineRow) (e : Fin r.edges) : Fin r.vertices × Fin r.vertices :=
  if h : e.val < r.tree.length then
    let p := r.tree[e.val].1 % (e.val+1)
    (⟨p,lt_trans (Nat.mod_lt _ (Nat.succ_pos _)) (by dsimp only [vertices]; omega)⟩,
      ⟨e.val+1,by dsimp only [vertices]; omega⟩)
  else
    let pair := (r.other[e.val-r.tree.length]?.getD default).1
    (⟨pair.1 % r.vertices,Nat.mod_lt _ (Nat.succ_pos _)⟩,⟨pair.2 % r.vertices,Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem connected (r : AffineRow) : connectedOn r.graph univ univ = true := by
  rw [connectedOn,decide_eq_true_eq]
  have pos : 0 < r.vertices := Nat.succ_pos _
  let root : Fin r.vertices := ⟨0,pos⟩
  refine ⟨⟨root,mem_univ _⟩,fun A ha hb => ?_⟩
  by_contra no
  have same (e : Fin r.edges) : (r.graph e).1 ∈ A ↔ (r.graph e).2 ∈ A := by
    by_contra neq
    apply no
    exact ⟨e,mem_univ _,mem_univ _,mem_univ _,by tauto⟩
  have path (j : ℕ) : ∀ hj : j < r.vertices, (⟨j,hj⟩ : Fin r.vertices) ∈ A ↔ root ∈ A := by
    induction j using Nat.strong_induction_on with
    | h j prior =>
      intro hj
      cases j with
      | zero => rfl
      | succ i =>
        have hit : i < r.tree.length := by dsimp only [vertices] at hj; omega
        let e : Fin r.edges := ⟨i,by rw [edges_eq]; omega⟩
        have edge := same e
        simp only [graph,e,hit,↓reduceDIte] at edge
        apply edge.symm.trans
        exact prior _ (Nat.mod_lt _ (Nat.succ_pos _)) _
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact (mem_sdiff.mp hv).2 ((path v v.isLt).mpr ((path u u.isLt).mp (mem_inter.mp hu).2))

def endpointSum (r : AffineRow) := (r.weights.map (fun p => p.1+p.2)).sum
def valid (r : AffineRow) : Bool :=
  decide (0 < r.massDen ∧ 0 < r.edgeDen ∧ 0 < r.massNum) &&
    r.weights.all (fun p => 0 < p.1+p.2)

def gain (r : AffineRow) : ℚ :=
  let scale : ℚ := 33323/50000
  (scale*r.massNum/r.massDen) *
    (2*r.other.length - scale*r.endpointSum/(2*r.edgeDen))

noncomputable section
def scale : ℝ := 33323/50000
def weight (r : AffineRow) : ℝ := scale*r.massNum/r.massDen
def start (r : AffineRow) (e : Fin r.edges) : ℝ := scale*r.weights[e.val].1/r.edgeDen
def finish (r : AffineRow) (e : Fin r.edges) : ℝ := scale*r.weights[e.val].2/r.edgeDen
def law (r : AffineRow) := V2Affine.law r.weight r.start r.finish

theorem positive (r : AffineRow) (ok : r.valid = true) :
    ∀ᵐ x ∂r.law, ∀ e, 0 < x e := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have dens := ok.1
  have dp : 0 < (r.edgeDen:ℝ) := by exact_mod_cast dens.2.1
  have sp : 0 < scale := by norm_num [scale]
  apply Measure.ae_smul_measure
  apply (ae_map_iff (V2Affine.measurable_metric _ _).aemeasurable ?_).mpr
  · have h := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
    filter_upwards [h] with z hz e
    have p := List.all_eq_true.mp ok.2 r.weights[e.val] (List.getElem_mem ..)
    have hnum : 0 < r.weights[e.val].1+r.weights[e.val].2 := by simpa using p
    have a : 0 ≤ r.start e := div_nonneg (mul_nonneg sp.le (Nat.cast_nonneg _)) dp.le
    have b : 0 ≤ r.finish e := div_nonneg (mul_nonneg sp.le (Nat.cast_nonneg _)) dp.le
    change 0 < r.start e + (r.finish e-r.start e)*z
    by_cases left : 0 < r.weights[e.val].1
    · have ha : 0 < r.start e := div_pos (mul_pos sp (Nat.cast_pos.mpr left)) dp
      nlinarith only [mul_pos ha (sub_pos.mpr hz.2),mul_nonneg b hz.1.le]
    · have right : 0 < r.weights[e.val].2 := by omega
      have hb : 0 < r.finish e := div_pos (mul_pos sp (Nat.cast_pos.mpr right)) dp
      nlinarith only [mul_nonneg a (sub_nonneg.mpr hz.2.le), mul_pos hb hz.1]
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))

theorem weight_nonnegative (r : AffineRow) : 0 ≤ r.weight := by unfold weight scale; positivity

theorem row_mass (r : AffineRow) : r.law.real Set.univ = r.weight := by
  rw [Measure.real,law,V2Affine.law_mass,ENNReal.toReal_ofReal (weight_nonnegative r)]

theorem endpoints (r : AffineRow) :
    lengthOn univ r.start + lengthOn univ r.finish = scale*r.endpointSum/r.edgeDen := by
  have eq : (∑ e : Fin r.edges, (r.weights[e.val].1 + r.weights[e.val].2)) = r.endpointSum := by
    rw [← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map r.weights (fun p => p.1+p.2))
  dsimp only [lengthOn,start,finish]
  rw [← sum_add_distrib,← eq]
  push_cast
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro e _
  ring

theorem row_gain (r : AffineRow) :
    2*((r.edges+1-r.vertices:ℕ):ℝ)*r.law.real Set.univ -
      (∫ x, lengthOn univ x ∂r.law) = (r.gain:ℝ) := by
  have rk : r.edges+1-r.vertices = r.other.length := by rw [edges_eq]; dsimp only [vertices]; omega
  rw [rk,row_mass]
  have mean := V2Affine.mean_cost r.weight (weight_nonnegative r) r.start r.finish
  rw [endpoints] at mean
  change _ - (∫ x, lengthOn univ x ∂V2Affine.law _ _ _) = _
  rw [mean]
  dsimp only [gain,weight,scale]
  push_cast
  ring

end
end AffineRow

noncomputable def family (rs : List AffineRow) : MetricFamily (Fin rs.length) where
  edges i := rs[i].edges
  vertices i := rs[i].vertices
  graph i := rs[i].graph
  law i := rs[i].law

theorem family_admissible (rs : List AffineRow) (ok : rs.all AffineRow.valid = true) :
    (family rs).Admissible := fun i => by
  let r := rs[i]
  exact ⟨@Measure.smul_finite _ _ _ (Measure.isFiniteMeasure_map V2Affine.unitLaw
    (V2Affine.metric r.start r.finish)) _ ENNReal.ofReal_ne_top,r.connected,
    r.positive (List.all_eq_true.mp ok r (List.getElem_mem ..)),V2Affine.law_integrable ..⟩

theorem family_gain (rs : List AffineRow) :
    2*(family rs).integratedRank - (family rs).integratedCost = ((rs.map AffineRow.gain).sum:ℚ) := by
  change 2*(∑ i : Fin rs.length, _ * rs[i].law.real Set.univ) -
    (∑ i : Fin rs.length, ∫ x, lengthOn univ x ∂rs[i].law) = _
  rw [mul_sum,← sum_sub_distrib]
  push_cast
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  rw [List.map_map]
  rw [← List.ofFn_getElem_eq_map rs (Rat.cast ∘ AffineRow.gain)]
  apply congrArg List.ofFn
  funext i

  rw [← mul_assoc]
  exact rs[i].row_gain

end DistinctCycleLengths.V2K14Fixed
