module
public import DistinctCycleLengths.RigidSplitIncidence
public import Mathlib.Data.Fin.Rev

/-! Independently reversing an oriented undirected link reverses its
private vertices and segments and yields the same incidence relation. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Mesh.Subdivision TwoTrees
open scoped Classical
variable {I V X : Type*} (g : I → V × V) (h : I → X × X) (v : V ≃ X) (d : I → ℕ)

def orient (i : I) := onEnds v (g i)=(h i)

def flipIndex (i : I) (n : ℕ) : Fin n ≃ Fin n := if orient g h v i then Equiv.refl _ else Fin.revPerm

def flipSeg : Seg d ≃ Seg d := Equiv.sigmaCongrRight (fun i => flipIndex g h v i (d i+1))

def flipNode : Node V d ≃ Node X d := v.sumCongr (Equiv.sigmaCongrRight (fun i => flipIndex g h v i (d i)))

private theorem point_zero' {A W : Type*} (G : A → W × W) (f : A → ℕ) (i : A) :
    point G f i 0=.inl (G i).1 := by simp [point]
private theorem point_last' {A W : Type*} (G : A → W × W) (f : A → ℕ) (i : A) :
    point G f i (f i+1)=.inl (G i).2 := by simp [point]
private theorem point_inner' {A W : Type*} (G : A → W × W) (f : A → ℕ) (i : A) (j : Fin (f i)) :
    point G f i (j.val+1)=.inr ⟨i,j⟩ := by simp [point,j.isLt]

private theorem aligned_point (i : I) (ok : orient g h v i) {k : ℕ} (bound : k≤d i+1) :
    flipNode g h v d (point g d i k)=point h d i k := by
  rcases index_cases bound with rfl|rfl|⟨j,rfl⟩
  · rw [point_zero',point_zero'];exact congrArg Sum.inl (congrArg Prod.fst ok)
  · rw [point_last',point_last'];exact congrArg Sum.inl (congrArg Prod.snd ok)
  · rw [point_inner',point_inner']
    change (Sum.inr (⟨i,flipIndex g h v i _ j⟩ : (i:I) × Fin (d i)) : Node X d) = _
    simp [flipIndex,ok]

private theorem reversed_point (same : ∀ i,SameEnds (onEnds v (g i)) (h i))
    (i : I) (reverse : ¬orient g h v i) {k : ℕ} (bound : k≤d i+1) :
    flipNode g h v d (point g d i k)=point h d i (d i+1-k) := by
  have eq := (same i).resolve_left reverse
  rcases index_cases bound with rfl|rfl|⟨j,rfl⟩
  · rw [Nat.sub_zero,point_zero',point_last'];exact congrArg Sum.inl (congrArg Prod.fst eq)
  · rw [Nat.sub_self,point_last',point_zero'];exact congrArg Sum.inl (congrArg Prod.snd eq)
  · have reflect : d i+1-(j.val+1) = j.rev.val+1 := by simp only [Fin.val_rev];omega
    rw [reflect,point_inner',point_inner']
    change (Sum.inr (⟨i,flipIndex g h v i _ j⟩ : (i:I) × Fin (d i)) : Node X d) = _
    simp [flipIndex,reverse]

theorem oriented_segments (same : ∀ i,SameEnds (onEnds v (g i)) (h i)) (s : Seg d) :
    SameEnds (onEnds (flipNode g h v d) (segments g d s)) (segments h d (flipSeg g h v d s)) := by
  rcases s with ⟨i,k⟩
  by_cases yes : orient g h v i
  · have eq : flipSeg g h v d ⟨i,k⟩=⟨i,k⟩ := by simp [flipSeg,flipIndex,yes]
    rw [eq];apply Or.inl;apply Prod.ext
    · simp only [onEnds,left_point];exact aligned_point _ _ _ _ _ yes k.isLt.le
    · simp only [onEnds,right_point];exact aligned_point _ _ _ _ _ yes k.isLt
  · have eq : flipSeg g h v d ⟨i,k⟩=⟨i,k.rev⟩ := by simp [flipSeg,flipIndex,yes]
    rw [eq];apply Or.inr;apply Prod.ext
    · simp only [onEnds,Prod.fst_swap,left_point,right_point]
      rw [reversed_point _ _ _ _ same _ yes k.isLt.le]
      congr 1;simp only [Fin.val_rev];omega
    · simp only [onEnds,Prod.snd_swap,left_point,right_point]
      rw [reversed_point _ _ _ _ same _ yes k.isLt]
      congr 1

end DistinctCycleLengths.RigidApex
