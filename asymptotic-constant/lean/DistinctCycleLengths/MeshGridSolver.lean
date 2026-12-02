module
public import DistinctCycleLengths.MeshCatalog
public import DistinctCycleLengths.MeshGrid
public import Mathlib.Data.Rat.BigOperators

/-! An executable rational lower approximation to the exact finite LP value.
Both the enumeration and its integer slot constraints are finite. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh
open Finset

def ratCoeff {k : ℕ} (b : MeshBlock k) : ℚ :=
  2*(blockRank b:ℚ)/k - (blockEdges b:ℚ)/(k:ℚ)^2

def gridDen (k p : ℕ) :=
  (p+1)*(⌈∑ b : MeshBlock k, |ratCoeff b|⌉₊+1)

abbrev Grid (k d : ℕ) := MeshBlock k → Fin (d+1)

def accepted {k d : ℕ} (u : Grid k d) : Bool :=
  decide (∀ j, (∑ b, multiplicity b j*(u b).val) ≤ d)

def ratScore {k d : ℕ} (u : Grid k d) : ℚ :=
  ∑ b, ratCoeff b * ((u b).val / (d:ℚ))

def gridValues (k d : ℕ) : Finset ℚ :=
  (univ : Finset (Grid k d)).image (fun u => if accepted u then ratScore u else 0)

/-- Exhaustive rational search. The parameter p bounds the error by 1/(p+1). -/
def gridValue (k p : ℕ) : ℚ :=
  (gridValues k (gridDen k p)).max' (univ_nonempty.image _)

theorem gridValue_nonneg (k p : ℕ) : 0 ≤ gridValue k p := by
  let u : Grid k (gridDen k p) := fun _ => 0
  have score : ratScore u = 0 := by simp [ratScore,u]
  have mem : (0:ℚ) ∈ gridValues k (gridDen k p) :=
    mem_image.mpr ⟨u,mem_univ _,by simp [score]⟩
  exact (gridValues k (gridDen k p)).le_max' _ mem

private theorem grid_feasible {k d : ℕ} (hd : 0<d) (u : Grid k d) :
    accepted u = true ↔ (fun i => ((u i).val:ℝ)/d) ∈ feasible (@multiplicity k) := by
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have slot (j) : slotLoad multiplicity (fun i => ((u i).val:ℝ)/d) j =
      ((∑ b, multiplicity b j * (u b).val : ℕ):ℝ)/d := by
    simp [slotLoad,Nat.cast_sum,Nat.cast_mul,sum_div,mul_div_assoc]
  rw [accepted,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) dp.le,fun j => ?_⟩
    rw [slot,div_le_one dp]
    exact_mod_cast h j
  · intro h j
    have b := h.2 j
    rw [slot,div_le_one dp] at b
    exact_mod_cast b

private theorem ratScore_cast {k d : ℕ} (u : Grid k d) :
    (ratScore u : ℝ) = objective blockRank blockEdges k (fun i => ((u i).val:ℝ)/d) := by
  simp [ratScore,objective,ratCoeff,Rat.cast_sum]

theorem gridValue_spec (k p : ℕ) :
    (gridValue k p : ℝ) ≤ meshValue k ∧ meshValue k ≤ gridValue k p + 1/(p+1:ℝ) := by
  let d := gridDen k p
  have hd : 0<d := by dsimp [d,gridDen]; positivity
  obtain ⟨y,hy,obj⟩ := meshValue_attained k
  have maximal (z) (hz : z ∈ feasible (@multiplicity k)) : objective blockRank blockEdges k z ≤ meshValue k := by
    obtain ⟨x,hx,hmax⟩ := exists_maximizer (@multiplicity k) catalogue_uses_slot blockRank blockEdges k
    apply le_csSup (s := objective (@blockRank k) blockEdges k '' feasible multiplicity)
      ⟨_,fun _ h => by obtain ⟨u,hu,rfl⟩ := h; exact hmax u hu⟩ (Set.mem_image_of_mem _ hz)
  have score (u : Grid k d) : (((if accepted u then ratScore u else 0 : ℚ):ℝ)) ≤ meshValue k := by
    by_cases ok : accepted u = true
    · simpa [ok,ratScore_cast] using maximal _ ((grid_feasible hd u).mp ok)
    · have z := maximal 0 (by simp [feasible,slotLoad])
      simpa [ok,objective] using z
  have cap : (gridValue k p : ℝ) ≤ meshValue k := by
    have mem := (gridValues k d).max'_mem (univ_nonempty.image _)
    obtain ⟨u,_,eq⟩ := mem_image.mp mem
    change ((gridValues k d).max' _ : ℝ) ≤ _
    rw [← eq]
    exact score u
  refine ⟨cap,?_⟩
  let c (b : MeshBlock k) := (ratCoeff b : ℝ)
  obtain ⟨u,ok,near⟩ := exists_grid_approximation (@multiplicity k) catalogue_uses_slot c hd hy
  have acc := (grid_feasible hd u).mpr ok
  have mem : ratScore u ∈ gridValues k d := by
    exact mem_image.mpr ⟨u,mem_univ _,by simp [acc]⟩
  have opt : (ratScore u:ℝ) ≤ gridValue k p := by exact_mod_cast (gridValues k d).le_max' _ mem
  have eps : (∑ b, |c b|)/d ≤ 1/(p+1:ℝ) := by
    have pp : (0:ℝ)<p+1 := by positivity
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) pp,one_mul]
    have h : (∑ b, |c b|) ≤ (⌈∑ b : MeshBlock k, |ratCoeff b|⌉₊:ℝ) := by
      dsimp only [c]
      simp_rw [← Rat.cast_abs,← Rat.cast_sum]
      exact_mod_cast Nat.le_ceil (∑ b : MeshBlock k, |ratCoeff b|)
    dsimp only [d,gridDen]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right h pp.le,pp.le]
  have same : (∑ b, c b*y b) = meshValue k := by simpa [c,ratCoeff,objective] using obj
  have gr : (∑ b, c b*((u b).val/(d:ℝ))) = (ratScore u:ℝ) := by simp [c,ratScore,Rat.cast_sum]
  rw [same,gr] at near
  linarith only [opt,near,eps]

end DistinctCycleLengths.Mesh
