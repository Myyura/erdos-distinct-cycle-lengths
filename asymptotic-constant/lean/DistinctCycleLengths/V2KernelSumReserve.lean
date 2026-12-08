module
public import DistinctCycleLengths.V2TwoSumPayment
public import DistinctCycleLengths.V2ThreeCutCoverage
public import DistinctCycleLengths.V2KernelCharacterLoads

/-! Exact entropy balance for the assembled families of actual simple
cycles at physical two-vertex sums and proper three-edge cuts. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh.EarCount TwoSum ThreeCut
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E V : Type} {g : E → V × V}

def sourceScore (P : Payment g) (s : Fin 2) : ℝ :=
  ∑ i,entropyValue (P.label i s).weight

def scoreBaseline (r : ℝ) : ℝ := 2*r+(r-2)*(1097/6000)

def sourceReserve [Fintype E] [Fintype V] (P : Payment g) (s : Fin 2) : ℝ :=
  sourceScore P s - scoreBaseline ((Fintype.card E:ℝ)-Fintype.card V+1)

section
attribute [local instance 3000] Classical.propDecidable

theorem physical_two_sum_score [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (D : PhysicalSplit g) (L : Payment D.leftEnds) (R : Payment D.rightEnds)
    (lu : L.UnitLoads) (ru : R.UnitLoads) (s : Fin 2) :
    sourceScore (TwoSum.assemble D L R) s = sourceScore L s + sourceScore R s - (8/3-kappa) := by
  let x (i : PartRows.Mark L) := (L.label i.val s).weight
  let y (i : PartRows.Mark R) := (R.label i.val s).weight
  have prod := portClass_entropy x y (by norm_num : (0:ℝ)<1)
    ((PartRows.virtual_weight L s).trans (lu s none)) ((PartRows.virtual_weight R s).trans (ru s none))
  simp only [div_one,entropyValue,Real.log_one,mul_zero,zero_div,mul_one,sub_zero] at prod
  change (∑ i : TwoSum.Index D L R,entropyValue (outputLabel D L R i s).weight) = _
  simp only [sourceScore,←PartRows.part_sum L,←PartRows.part_sum R,
    Fintype.sum_sum_type,Fintype.sum_prod_type,outputLabel,join,one_mul]
  change _ + (_ + ∑ i,∑ j,entropyValue (x i * y j)) = _
  have eq : (∑ i,∑ j,entropyValue (x i*y j)) =
      (∑ i,entropyValue (x i)) + (∑ j,entropyValue (y j)) - (8/3-kappa) := by
    simpa [entropyValue] using prod
  rw [eq]
  dsimp only [x,y]
  ring

theorem physical_two_sum_reserve [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (D : PhysicalSplit g) (L : Payment D.leftEnds) (R : Payment D.rightEnds)
    (lu : L.UnitLoads) (ru : R.UnitLoads) (s : Fin 2) :
    sourceReserve (TwoSum.assemble D L R) s = sourceReserve L s + sourceReserve R s := by
  have h : ((Fintype.card (Option ↥D.left.edges):ℝ)-Fintype.card ↥D.left.verts+1) +
      ((Fintype.card (Option ↥D.right.edges):ℝ)-Fintype.card ↥D.right.verts+1) =
      ((Fintype.card E:ℝ)-Fintype.card V+1)+1 := by exact_mod_cast D.euler_rank
  rw [sourceReserve,physical_two_sum_score D L R lu ru s,sourceReserve,sourceReserve]
  simp only [PhysicalSplit.flip]
  unfold scoreBaseline kappa
  linarith only [h]

end

variable {A X : Type} {h : A → X × X} {u : Fin 3 → V} {v : Fin 3 → X}

theorem physical_three_cut_score (L : Payment (cap g u)) (R : Payment (cap h v))
    (lu : L.UnitLoads) (ru : R.UnitLoads) (s : Fin 2) :
    sourceScore (ThreeCut.assemble L R) s = sourceScore L s + sourceScore R s - 4 := by
  let lr := CapPayment.rows L s
  let rr := CapPayment.rows R s
  have p (k : Fin 3) := portClass_entropy (fun i => (lr.label (some k) i).weight)
    (fun j => (rr.label (some k) j).weight) (by norm_num : (0:ℝ)<1/2)
    (lr.half (fun e => (CapPayment.port L s e).trans (lu s _)) k)
    (rr.half (fun e => (CapPayment.port R s e).trans (ru s _)) k)
  have half : entropyValue (1/2)=4/3 := by
    have pos := (Real.log_pos (by norm_num : 1<(2:ℝ))).ne'
    unfold entropyValue
    rw [one_div,Real.log_inv]
    field_simp
    ring
  have p' (k : Fin 3) :
      (∑ i,∑ j,entropyValue (2*(lr.label (some k) i).weight*(rr.label (some k) j).weight)) =
      (∑ i,entropyValue (lr.label (some k) i).weight) +
        (∑ j,entropyValue (rr.label (some k) j).weight)-4/3 := by
    have eq := p k
    rw [half] at eq
    simpa [div_div_eq_mul_div,mul_assoc,mul_left_comm,mul_comm] using eq
  have groups := sum_congr (s₁:=univ) rfl (fun k _ => p' k)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin] at groups
  unfold sourceScore
  rw [←CapPayment.partition L,←CapPayment.partition R]
  simp only [ThreeCut.assemble,Rows.value,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    Fintype.sum_option,join]
  dsimp only [lr,rr,CapPayment.rows] at groups ⊢
  rw [groups]
  norm_num
  ring

theorem physical_three_cut_reserve [Fintype E] [Fintype A] [Fintype V] [Fintype X]
    (L : Payment (cap g u)) (R : Payment (cap h v)) (lu : L.UnitLoads) (ru : R.UnitLoads) (s : Fin 2) :
    sourceReserve (ThreeCut.assemble L R) s = sourceReserve L s + sourceReserve R s := by
  rw [sourceReserve,physical_three_cut_score L R lu ru s,sourceReserve,sourceReserve]
  simp only [scoreBaseline,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

end
end DistinctCycleLengths.V2.TwoState.Hull
