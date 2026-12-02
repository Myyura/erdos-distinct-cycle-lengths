module

public import DistinctCycleLengths.MeshRoundedCapacity
public import DistinctCycleLengths.MeshBoundedBlocks

/-! Lemma 3.3 on metric families of bounded-cycle types. The output is
a point of the actual finite catalogue LP. Multiplicities of identical
columns are added after integrating the finite sample law. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset MeasureTheory MetricFamily EarCount BlockSplit
open scoped Classical BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] (F : MetricFamily ι)

/-- Poisson discretization to the mesh with its explicit zero-slot loss. -/
theorem rounding_feasible_supported {k : ℕ} (hk : 0 < k) (h : F.Admissible) (cap : F.cycleMeasure ≤ volume)
    (P : MeshBlock k → Prop)
    (plan : ∀ i (a : samples k (F.edges i)), ∃ z : MeshBlock k → ℕ,
      (∀ b, 0 < z b → P b) ∧ (∀ j, load z j ≤ roundedSlot (F.graph i) (fun e => (a e).val) (j.val+1)) ∧
      2*k*(F.edges i+1-F.vertices i) + edgeBill z ≤ (∑ e, (a e).val) +
        2*k*(rankBill z + roundedSlot (F.graph i) (fun e => (a e).val) 0)) :
    ∃ y ∈ feasible (@multiplicity k), (∀ b, 0 < y b → P b) ∧
      2*F.integratedRank - F.integratedCost - 2/(k:ℝ) ≤ objective blockRank blockEdges k y := by
  let T := (i : ι) × samples k (F.edges i)
  let mass (p : T) := weight (F.law p.1) p.2
  have nonneg (p : T) : 0 ≤ mass p := weight_nonneg _ (h p.1).2.2.1 _
  let mean (f : T → ℝ) := ∑ p, mass p * f p
  have monotone {f g : T → ℝ} (hg : ∀ p, f p ≤ g p) : mean f ≤ mean g :=
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hg p) (nonneg p)
  have add (f g : T → ℝ) : mean (fun p => f p + g p) = mean f + mean g := by
    simp [mean,mul_add,sum_add_distrib]
  have scale (a : ℝ) (f : T → ℝ) : mean (fun p => a * f p) = a * mean f := by
    simp [mean,mul_sum,mul_left_comm]
  let source (p : T) : ℝ := (F.edges p.1 + 1 - F.vertices p.1 : ℕ)
  let cost (p : T) : ℝ := (∑ e, (p.2 e).val : ℕ)
  let slot (j : ℕ) (p : T) : ℝ := roundedSlot (F.graph p.1) (fun e => (p.2 e).val) j
  have ranks : mean source = F.integratedRank := by
    dsimp only [mean]
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    let := (h i).1
    change ∑ a : samples k (F.edges i), weight (F.law i) a * _ = _
    dsimp only [source]
    rw [← sum_mul,weight_total k _ (h i).2.2.1,mul_comm]
  have costs : mean cost ≤ k * F.integratedCost := by
    dsimp only [mean]
    rw [Fintype.sum_sigma,integratedCost,mul_sum]
    apply sum_le_sum
    intro i _
    let := (h i).1
    simpa only [mass,cost,Nat.cast_sum] using scaled_cost k (F.law i) (h i).2.2.1 (h i).2.2.2
  have slots (j : ℕ) (hj : j ≤ 4*k^2) : mean (slot j) ≤ 1/(k:ℝ) := by
    dsimp only [mean]
    rw [Fintype.sum_sigma]
    exact family_slot F h cap hk j hj
  choose z keep rows prices using fun p : T => plan p.1 p.2
  let col (b : MeshBlock k) (p : T) : ℝ := z p b
  let y (b : MeshBlock k) := (k:ℝ) * mean (col b)
  have sum_cols (f : MeshBlock k → ℝ) : ∑ b, f b * mean (col b) =
      mean (fun p => ∑ b, f b * col b p) := by
    simp only [mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun b _ => mul_left_comm ..
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have feasible_y : y ∈ feasible multiplicity := by
    refine ⟨fun b => mul_nonneg kp.le (sum_nonneg fun p _ => mul_nonneg (nonneg p) (Nat.cast_nonneg _)),?_⟩
    intro j
    have low : mean (fun p => ∑ b, (multiplicity b j : ℝ)*col b p) ≤ mean (slot (j.val+1)) := by
      apply monotone
      intro p
      simpa only [slot,col,load,Nat.cast_sum,Nat.cast_mul,mul_comm] using
        (show ((load (z p) j : ℕ) : ℝ) ≤ slot (j.val+1) p by dsimp only [slot]; exact_mod_cast rows p j)
    have upper := low.trans (slots (j.val+1) j.isLt)
    have scaled := mul_le_mul_of_nonneg_left upper kp.le
    rw [mul_one_div_cancel kp.ne'] at scaled
    unfold slotLoad
    simp only [y,mul_left_comm (multiplicity _ _ : ℝ) (k:ℝ),← mul_sum,sum_cols]
    exact scaled
  let R (p : T) : ℝ := rankBill (z p)
  let E (p : T) : ℝ := edgeBill (z p)
  have expect : (2*(k:ℝ))*F.integratedRank + mean E ≤ (k:ℝ)*F.integratedCost +
      (2*k)*(mean R + 1/(k:ℝ)) := by
    have raw : mean (fun p => (2*(k:ℝ))*source p + E p) ≤
        mean (fun p => cost p + (2*(k:ℝ))*(R p + slot 0 p)) := by
      apply monotone
      intro p
      dsimp only [source,E,cost,R,slot]
      exact_mod_cast prices p
    rw [add,scale,ranks,add,scale,add] at raw
    have s₀ := slots 0 (Nat.zero_le _)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 2*k by positivity) (sub_nonneg.mpr s₀)]
  have expandBill (p : T) (f : MeshBlock k → ℕ) :
      (∑ b, (f b : ℝ) * col b p) = ((∑ b, z p b * f b : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun b _ => by rw [Nat.cast_mul]; exact mul_comm ..
  have obj : objective blockRank blockEdges k y = 2*mean R - mean E/(k:ℝ) := by
    calc
      _ = ∑ b, (2*(blockRank b:ℝ) - (blockEdges b:ℝ)/(k:ℝ))*mean (col b) := by
        apply sum_congr rfl; intro b _
        dsimp only [y]
        field_simp
      _ = 2*(∑ b, (blockRank b:ℝ)*mean (col b)) - (∑ b, (blockEdges b:ℝ)*mean (col b))/(k:ℝ) := by
        rw [mul_sum,sum_div,← sum_sub_distrib]
        exact sum_congr rfl fun b _ => by ring
      _ = _ := by
        rw [sum_cols,sum_cols]
        simp only [expandBill]; rfl
  have keep_y (b : MeshBlock k) (pos : 0 < y b) : P b := by
    by_contra fail
    have zero (p : T) : z p b = 0 := Nat.eq_zero_of_not_pos (fun h => fail (keep p b h))
    simp [y,mean,col,zero] at pos
  refine ⟨y,feasible_y,keep_y,?_⟩
  rw [obj]
  field_simp at expect ⊢
  nlinarith

theorem rounding_feasible {k : ℕ} (hk : 0 < k) (h : F.Admissible) (cap : F.cycleMeasure ≤ volume)
    (bounded : ∀ i, BoundedBlocks (F.graph i) k) :
    ∃ y ∈ feasible (@multiplicity k),
      2*F.integratedRank - F.integratedCost - 2/(k:ℝ) ≤ objective blockRank blockEdges k y := by
  have vertices (i : ι) : 0 < F.vertices i := by
    have conn := (h i).2.1
    rw [connectedOn,decide_eq_true_eq] at conn
    obtain ⟨v,-⟩ := conn.1
    exact Nat.zero_lt_of_lt v.isLt
  obtain ⟨y,hy,_,profit⟩ := rounding_feasible_supported F hk h cap (fun _ => True) (fun i a => by
    obtain ⟨z,slots,bill⟩ := sample_rows_bounded (F.graph i) (fun e => (a e).val) hk (vertices i) (bounded i)
    exact ⟨z,fun _ _ => trivial,slots,bill⟩)
  exact ⟨y,hy,profit⟩

theorem mesh_rounding {k : ℕ} (hk : 0 < k) (h : F.Admissible) (cap : F.cycleMeasure ≤ volume)
    (bounded : ∀ i, BoundedBlocks (F.graph i) k) :
    2*F.integratedRank - F.integratedCost - 2/(k:ℝ) ≤ meshValue k := by
  obtain ⟨y,hy,profit⟩ := rounding_feasible F hk h cap bounded
  obtain ⟨z,hz,maximal⟩ := exists_maximizer (@multiplicity k) catalogue_uses_slot blockRank blockEdges k
  apply profit.trans
  change _ ≤ sSup (objective (@blockRank k) blockEdges k '' feasible multiplicity)
  apply le_csSup (s := objective (@blockRank k) blockEdges k '' feasible multiplicity)
    ⟨objective blockRank blockEdges k z,?_⟩ (Set.mem_image_of_mem _ hy)
  rintro _ ⟨a,ha,rfl⟩
  exact maximal _ ha

/-- Every fixed finite set of graph types eventually satisfies the cycle
cutoff, without a uniform bound supplied by the caller. -/
theorem eventually_mesh_rounding (h : F.Admissible) (cap : F.cycleMeasure ≤ volume) :
    ∀ᶠ k : ℕ in Filter.atTop, 2*F.integratedRank-F.integratedCost-2/k ≤ meshValue k := by
  let q := ∑ i, (cycles (F.graph i)).card
  filter_upwards [Filter.eventually_ge_atTop (q+1)] with k hk
  apply mesh_rounding F (by omega) h cap
  intro i
  apply boundedBlocks_of_count
  have le : (cycles (F.graph i)).card ≤ q := single_le_sum (f := fun j => (cycles (F.graph j)).card) (fun _ _ => Nat.zero_le _) (mem_univ i)
  nlinarith

end
end DistinctCycleLengths.Mesh.Poisson
