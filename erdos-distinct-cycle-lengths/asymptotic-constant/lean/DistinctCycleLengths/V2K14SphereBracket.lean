module
public import DistinctCycleLengths.V2K14SphereRational
public import DistinctCycleLengths.MeshSubdivisionRows
public import Mathlib.Data.Nat.Sqrt

/-! Integer square roots produce outward rational radii at arbitrary
precision. An explicit group of fixed spherical rows has a strictly
positive first shift coordinate on every edge. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow
open Finset Mesh Mesh.Subdivision MeasureTheory MetricFamily

/-- The raw integer shift coordinates are measured in units of 1/edgeDen.
Refining each unit into k parts permits outward rounding without real arithmetic. -/
def radialFloor (r : SphereRow) (C : Finset (Fin r.base.edges)) (k : ℕ) :=
  Nat.sqrt ((r.shiftSquare C).toNat*k^2)

def lowerRadius (r : SphereRow) (C : Finset (Fin r.base.edges)) (k : ℕ) : ℚ :=
  (r.radialFloor C k:ℚ)/((r.base.edgeDen:ℚ)*k)

def upperRadius (r : SphereRow) (C : Finset (Fin r.base.edges)) (k : ℕ) : ℚ :=
  ((r.radialFloor C k:ℚ)+1)/((r.base.edgeDen:ℚ)*k)

theorem rounded_cycle_profile (r : SphereRow) (C : Finset (Fin r.base.edges))
    (hd : r.dim = 3 ∨ r.dim = 5) (d : 0 < r.base.edgeDen)
    (pos : 0 < r.shiftSquare C) (k : ℕ) (hk : 0 < k) :
    r.law.map (lengthOn C) ≤ r.upperProfile C (r.lowerRadius C k) (r.upperRadius C k) := by
  let q := (r.shiftSquare C).toNat
  let m := r.radialFloor C k
  have qp : 0 < q := by dsimp [q]; omega
  have qi : (q:ℤ) = r.shiftSquare C := Int.toNat_of_nonneg pos.le
  have mpos : 0 < m := Nat.sqrt_pos.mpr (Nat.mul_pos qp (pow_pos hk 2))
  have lower : m^2 ≤ q*k^2 := Nat.sqrt_le' _
  have upper : q*k^2 ≤ (m+1)^2 := (Nat.lt_succ_sqrt' _).le
  have kp : 0 < (k:ℚ) := Nat.cast_pos.mpr hk
  have dp : 0 < (r.base.edgeDen:ℚ) := Nat.cast_pos.mpr d
  have sq (a : ℚ) : ((r.base.edgeDen:ℚ)*(a/((r.base.edgeDen:ℚ)*k)))^2 = a^2 / (k:ℚ)^2 := by
    field_simp
  have hiq : (r.shiftSquare C:ℚ) = (q:ℚ) := by exact_mod_cast qi.symm
  apply r.cycle_le_rational_profile C hd d
  · exact div_pos (Nat.cast_pos.mpr mpos) (mul_pos dp kp)
  · exact div_nonneg (by positivity) (mul_pos dp kp).le
  · rw [lowerRadius,sq,hiq,div_le_iff₀ (pow_pos kp 2)]
    exact_mod_cast lower
  · rw [upperRadius,sq,hiq,le_div_iff₀ (pow_pos kp 2)]
    exact_mod_cast upper

def positiveFirst (r : SphereRow) : Bool :=
  decide (0 < r.dim) && (List.range r.base.edges).all (fun e => 0 < r.entry e 0)

def directedRows := sphereRows.filter positiveFirst

theorem directed_count : directedRows.length = 11 := by decide +kernel

/-- Every physical cycle in these eleven laws has a nonzero resultant,
including cycles with repeated edge parameter vectors. -/
theorem directed_shift_pos (r : SphereRow) (hr : r ∈ directedRows)
    (C : Finset (Fin r.base.edges)) (hc : C ∈ Mesh.cycles r.base.graph) : 0 < r.shiftSquare C := by
  obtain ⟨_,data⟩ := List.mem_filter.mp hr
  simp only [positiveFirst,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at data
  let j : Fin r.dim := ⟨0,data.1⟩
  have part : 0 < ∑ e ∈ C, r.entry e.val j.val :=
    sum_pos (fun e _ => data.2 e.val e.isLt) (((mem_cycles_iff ..).mp hc).1.1)
  exact (sq_pos_of_pos part).trans_le
    (single_le_sum (f := fun i : Fin r.dim => (∑ e ∈ C, r.entry e.val i.val)^2)
      (fun i _ => sq_nonneg _) (mem_univ j))

theorem directed_cycle_profile (r : SphereRow) (hr : r ∈ directedRows)
    (C : Finset (Fin r.base.edges)) (hc : C ∈ Mesh.cycles r.base.graph) (k : ℕ) (hk : 0 < k) :
    r.law.map (lengthOn C) ≤ r.upperProfile C (r.lowerRadius C k) (r.upperRadius C k) := by
  have mem := (List.mem_filter.mp hr).1
  have ok := List.all_eq_true.mp sphere_valid r mem
  simp only [SphereRow.valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact r.rounded_cycle_profile C (of_decide_eq_true (List.all_eq_true.mp sphere_dimensions r mem))
    ok.1.1.2.1 (r.directed_shift_pos hr C hc) k hk

end DistinctCycleLengths.V2K14Fixed.SphereRow
