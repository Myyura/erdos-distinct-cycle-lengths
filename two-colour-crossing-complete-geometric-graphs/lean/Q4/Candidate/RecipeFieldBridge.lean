import Q4.Candidate.ActualRecipe
import Q4.Candidate.ConstructionResourcesInteger

/-! The recipe's beta and two slopes can be read from three actual palette
fields. This gives the bit evaluator one shared finite edge-sum interface,
instead of a separate implementation of the affine counting formula. -/
namespace Q4.Candidate.RecipeFieldBridge
open Q4.Candidate.ConvexSeparation Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteClassEnergy Q4.Candidate.ProposedPalette
open Q4.Candidate.OriginalCapAlternation Q4.Candidate.PaletteCounting
open scoped BigOperators

def paletteOnly {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (e : Inner O) (c : Bool) : ℤ :=
  ∑f : Inner O, if ComputedCore.chosen site f then
    ConstructionResourcesInteger.atom ys ts rs (C e) (C f) c (paletteBit site f) else 0

theorem palette_difference {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (e : Inner O) :
    paletteOnly ys ts rs site e true-paletteOnly ys ts rs site e false=
      globalField ys site e.val.1 e.val.2 := by
  unfold paletteOnly globalField palette
  rw [←Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  have he : Cross ys ts rs (C e) (C f) ↔ cross ys e.val.1 e.val.2 f.val.1 f.val.2 := Iff.rfl
  simp only [ConstructionResourcesInteger.atom,ComputedCore.chosen,decide_eq_true_eq,he]
  by_cases ha : allowed (site f.val.1) (site f.val.2)
  · simp only [ite_eq_left ha]
    cases hc : paletteBit site f <;> by_cases hx : cross ys e.val.1 e.val.2 f.val.1 f.val.2 <;>
      simp [hx,PaletteCounting.spin]
  · simp [ha]

def referenceEdge (S W D : ℕ) (pi : Equiv.Perm (Fin S)) (j : Fin S) (r t : Fin W) :
    Inner (S*W+D+S*W) :=
  ⟨(earlyEndpoint S W D pi j r,lateEndpoint S W D pi j t),by
    change j.val*W+r.val<S*W+D+(pi.symm j).val*W+t.val
    have hj := Nat.mul_le_mul_right W (show j.val+1≤S by omega)
    have hr := r.isLt
    nlinarith⟩

theorem beta_from_palette {S W D B P : ℕ} (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (ys : Fin (S*W+D+S*W)→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (j : Fin S) :
    paletteOnly ys ts rs (indexedSite S W D hW pi) (referenceEdge S W D pi j ⟨0,hW⟩ ⟨0,hW⟩) true-
      paletteOnly ys ts rs (indexedSite S W D hW pi) (referenceEdge S W D pi j ⟨0,hW⟩ ⟨0,hW⟩) false=
      ActualRecipe.beta hW pi ys j := palette_difference _ _ _ _ _

/-- Three finite field evaluations recover the exact already-proved slopes;
the positive actual slopes make the natural-number conversion exact. -/
theorem slopes_from_fields (S W D : ℕ) (hS : 0<S) (hW : 2≤W) (pi : Equiv.Perm (Fin S))
    (ys : Fin (S*W+D+S*W)→ℚ) (hy : StrictMono ys) (hD : 2*S*W<D) (j : Fin S) :
    let hw : 0<W := by omega
    let site := indexedSite S W D hw pi
    let beta := globalField ys site (earlyEndpoint S W D pi j ⟨0,hw⟩) (lateEndpoint S W D pi j ⟨0,hw⟩)
    (beta-globalField ys site (earlyEndpoint S W D pi j ⟨1,hW⟩) (lateEndpoint S W D pi j ⟨0,hw⟩)).toNat=
      ActualRecipe.leftSlope S W D hw pi j ∧
    (beta-globalField ys site (earlyEndpoint S W D pi j ⟨0,hw⟩) (lateEndpoint S W D pi j ⟨1,hW⟩)).toNat=
      ActualRecipe.rightSlope S W D hw pi j := by
  dsimp only
  have h := (ActualRecipe.palette_affine (S:=S) (W:=W) (D:=D) hS (by omega) pi ys hy hD j).2.2.2
  have hl := h ⟨1,hW⟩ ⟨0,by omega⟩
  have hr := h ⟨0,by omega⟩ ⟨1,hW⟩
  simp only [Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,sub_zero] at hl hr
  unfold ActualRecipe.beta at hl hr
  have hleft : globalField ys (indexedSite S W D (by omega) pi)
      (earlyEndpoint S W D pi j ⟨0,by omega⟩) (lateEndpoint S W D pi j ⟨0,by omega⟩)-
      globalField ys (indexedSite S W D (by omega) pi)
      (earlyEndpoint S W D pi j ⟨1,hW⟩) (lateEndpoint S W D pi j ⟨0,by omega⟩)=
      (ActualRecipe.leftSlope S W D (by omega) pi j:ℤ) := by omega
  have hright : globalField ys (indexedSite S W D (by omega) pi)
      (earlyEndpoint S W D pi j ⟨0,by omega⟩) (lateEndpoint S W D pi j ⟨0,by omega⟩)-
      globalField ys (indexedSite S W D (by omega) pi)
      (earlyEndpoint S W D pi j ⟨0,by omega⟩) (lateEndpoint S W D pi j ⟨1,hW⟩)=
      (ActualRecipe.rightSlope S W D (by omega) pi j:ℤ) := by omega
  rw [hleft,hright,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨rfl,rfl⟩

#print axioms palette_difference
#print axioms beta_from_palette
#print axioms slopes_from_fields
end Q4.Candidate.RecipeFieldBridge
