module
public import DistinctCycleLengths.V2TwoSumPayment
public import DistinctCycleLengths.V2ThreeCutPayment
public import DistinctCycleLengths.PaperCoverageComponents

/-! Graphwise reduction for the two-state price. The leaf obligations of the
SPQR tree and the area/line estimates are separate mathematical inputs. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Structure Mesh Mesh.Subdivision Mesh.Cutoff Mesh.BlockSplit RigidApex TwoTrees
open MetricFamily MeasureTheory Set
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Certified terminal cases propagate through the actual two-split tree.
At each node the old graph and both child graphs use the same physical edge
names as in the decomposition. -/
theorem spqr_transfer (μ : Fin 2 → ℝ) (prob : ∑ s, μ s=1) (A : (Fin 2 → Label) → Prop)
    (stable : ∀ x y, A x → A y → A (fun s => join 1 2 (x s) (y s)))
    (small : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
      (G : E → V × V), BiconnectedOn G univ univ → Fintype.card V ≤ 3 → underlying G=⊤ → Coverage G μ A)
    (rigid : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
      (G : E → V × V), BiconnectedOn G univ univ → VertexConnectivity (underlying G) 3 → Coverage G μ A)
    {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (G : E → V × V) (hg : BiconnectedOn G univ univ) : Coverage G μ A := by
  have tree := two_sum_decomposition hg
  clear hg
  induction tree with
  | small conn sz c => exact small _ conn sz c
  | rigid conn c => exact rigid _ conn c
  | split D _ _ left right => exact TwoSum.coverage (PhysicalSplit.ofTwoSplit D) μ prob A stable left right

/-- Integrating weights over the common state preserves each unit edge load. -/
theorem payment_bound {m n : ℕ} {G : Edges m n} (D : Payment G)
    (μ : Fin 2 → ℝ) (prob : ∑ s, μ s=1) (unit : D.UnitLoads) (pay : D.Pays μ)
    {p : ℝ → ℝ} (pos : ∀ z, 0 ≤ p z) (x : Fin m → ℝ)
    (lines : ∀ i, (∑ s, μ s*((D.label i s).height-(D.label i s).weight*lengthOn (D.edges i) x))
      ≤ p (lengthOn (D.edges i) x)) :
    2*((m:ℝ)-n+1)-lengthOn univ x ≤ ∑ C ∈ cycles G, p (lengthOn C x) := by
  let f (C : Finset (Fin m)) := p (lengthOn C x)
  have inc : ∀ i, D.edges i ∈ cycles G := fun i =>
    (mem_cycles_iff G _).mpr ((EarCount.abstract_circuit_iff G _).mp (D.valid i))
  have sumLine := sum_le_sum (s := univ) (fun i _ => lines i)
  have addUnused : ∑ i, f (D.edges i) ≤ ∑ C∈cycles G,f C := by
    let e : D.I ↪ Finset (Fin m) := ⟨D.edges,D.unique⟩
    change (∑ i, f (e i)) ≤ _
    rw [← sum_map (f := f) univ e]
    apply sum_le_sum_of_subset_of_nonneg _ (fun C _ _ => pos _)
    intro C hC
    obtain ⟨i,_,rfl⟩ := mem_map.mp hC
    exact inc i
  have lhs : (∑ i, ∑ s, μ s*((D.label i s).height-(D.label i s).weight*lengthOn (D.edges i) x)) =
      (∑ s, μ s * D.height s)-lengthOn univ x := by
    rw [sum_comm]
    have cost (s : Fin 2) : ∑ i, (D.label i s).weight*lengthOn (D.edges i) x = lengthOn univ x := by
      have exp (i : D.I) : (D.label i s).weight*lengthOn (D.edges i) x =
          ∑ e, (if e∈D.edges i then (D.label i s).weight else 0)*x e := by
        simp [lengthOn,mul_sum,ite_mul]
      simp_rw [exp]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_mul]
      convert! ((congrArg (·*x e) (unit s e)).trans (one_mul _)) using 5
      unfold Payment.load
      apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    simp_rw [← mul_sum,sum_sub_distrib,cost,mul_sub]
    simp only [sum_sub_distrib,← sum_mul,prob,one_mul,Payment.height]
  rw [lhs] at sumLine
  simp only [Payment.Pays,Fintype.card_fin] at pay
  exact ((sub_le_sub_right pay _).trans sumLine).trans addUnused

/-- Passing a nonnegative graphwise price from every cyclic block to general
graphs. All projections here are onto the actual cyclic blocks of the input. -/
theorem from_blocks (p : ℝ → ℝ) (pos : ∀ t, 0 ≤ p t)
    (block : ∀ {m n : ℕ} (G : Edges m n), isCyclicBlock G=true →
      ∀ x : Fin m → ℝ, (∀ e, 0 < x e) →
      2*((m+1-n : ℕ):ℝ) - lengthOn univ x ≤ ∑ C∈cycles G,p (lengthOn C x))
    {m n : ℕ} (G : Edges m n) (x : Fin m → ℝ) (hx : ∀ e, 0<x e) :
    2*(eulerRank G:ℝ)-lengthOn univ x ≤ ∑ C∈cycles G, p (lengthOn C x) := by
  let P := allBlocks G
  let f (s : ↥(cycles G)) := p (lengthOn s.val x)
  have bound (a : ↥P) :
      2*(pieceRank G a.val:ℝ) - pieceCost G x a.val ≤
        ∑ s : ↥(cycles (encoded G a.val.property.2.1)),f (cycleSource G ⟨a,s⟩) := by
    have h := block (encoded G a.val.property.2.1)
      (encoded_block G a.val.property.2.1 a.val.property.2.2) (lengths G a.val x) (fun e => hx _)
    rw [← restricted_cost G a.val x]
    apply h.trans_eq
    rw [← sum_coe_sort]
    exact sum_congr rfl fun s _ => congrArg p (restricted_length G a.val s.val x)
  have sum := (sum_le_sum (s:=univ) (fun a _ => bound a)).trans (sums_on_blocks G f fun _ => pos _)
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_coe_sort,sum_coe_sort,(allBlocks_spec G).2] at sum
  have cost := cost_bound G P (allBlocks_spec G).1 univ (fun _ _ => subset_univ _) x (fun e => (hx e).le)
  rw [← sum_coe_sort (cycles G)]
  exact (sub_le_sub_left cost _).trans sum

/-- A line envelope paying every cyclic block is a price for the full
variational dual, including connected graphs with bridges or no cycles. -/
theorem price_of_block_coverage (μ : Fin 2 → ℝ) (prob : ∑ s, μ s=1)
    (A : (Fin 2 → Label) → Prop) (p : ℝ → ℝ) (meas : Measurable p)
    (pos : ∀ t, 0 ≤ p t) (integ : IntegrableOn p (Ioi 0))
    (line : ∀ a, A a → ∀ t : ℝ, 0 < t →
      (∑ s, μ s*((a s).height-(a s).weight*t)) ≤ p t)
    (blocks : ∀ {m n : ℕ} (G : Edges m n), isCyclicBlock G=true → Coverage G μ A) :
    IsCyclePrice p := by
  refine ⟨meas,pos,integ,?_⟩
  intro m n G connected x hx
  have local_bound {m n : ℕ} (H : Edges m n) (block : isCyclicBlock H=true)
      (y : Fin m → ℝ) (hy : ∀ e,0 < y e) :
      2*((m+1-n : ℕ):ℝ) - lengthOn univ y ≤ ∑ c∈cycles H,p (lengthOn c y) := by
    by_cases enough : n≤m+1
    · obtain ⟨D,unit,allowed,pay⟩ := blocks H block
      have h := payment_bound D μ prob unit pay pos y (fun i => line _ (allowed i) _
        (sum_pos (fun e _ => hy e) (D.valid i).1))
      rw [Nat.cast_sub enough,Nat.cast_add,Nat.cast_one]
      linarith only [h]
    · have zero : m+1-n=0 := by omega
      rw [zero,Nat.cast_zero,mul_zero,zero_sub]
      exact (neg_nonpos.mpr (sum_nonneg fun e _ => (hy e).le)).trans (sum_nonneg fun c _ => pos _)
  have bound := from_blocks p pos local_bound G x hx
  have nonempty : Nonempty (Components G) := by
    simp only [connectedOn,decide_eq_true_eq] at connected
    obtain ⟨v,_⟩ := connected.1
    exact ⟨cl G v⟩
  have : Finite (Components G) := by unfold Components; infer_instance
  have : 0<Nat.card (Components G) := Nat.card_pos
  have rank : m+1-n ≤ eulerRank G := by unfold eulerRank; omega
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rank) (by norm_num : (0:ℝ) ≤ 2)) _).trans bound

end
end DistinctCycleLengths.V2.TwoState
