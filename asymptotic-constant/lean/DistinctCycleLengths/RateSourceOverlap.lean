module
public import DistinctCycleLengths.RateOverlap

/-! Weighted intersections of one geometric subdivision source with an
arbitrary fixed set of length and budget labels. -/
@[expose] public section
namespace DistinctCycleLengths.RateOverlap
open Finset PackingGeom Mesh.EarCount
open scoped Classical
noncomputable section
variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable {B H D : ℕ}

abbrev Draw (I : Type*) (B H : ℕ) (q : (I → Fin B) → ℕ) :=
  (x : I → Fin B) × (Fin (q x) → Fin H)

def slots (s : C → Finset I) {q : (I → Fin B) → ℕ} (z : Draw I B H q) : Finset (ℕ ⊕ Fin H) :=
  (univ.image (fun i => cycleLen z.1 (s i))).disjSum (univ.image z.2)

def law (θ : ℝ) {q : (I → Fin B) → ℕ} (z : Draw I B H q) :=
  PackingGeom.weight θ z.1 * ((H:ℝ)^(q z.1))⁻¹

private theorem sum_budget (P : (Fin B → Fin H) → Prop) :
    (∑ y, if P y then ((H:ℝ)^B)⁻¹ else 0) = RateBudget.mass P := by
  rw [← sum_filter]; simp [RateBudget.mass,div_eq_mul_inv]

private theorem sum_geom (θ : ℝ) (P : (I → Fin B) → Prop) :
    (∑ x, if P x then PackingGeom.weight θ x else 0) = PackingGeom.mass θ P := by
  simp only [PackingGeom.mass,sum_filter]; congr; exact Subsingleton.elim _ _

private theorem image_hits {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y) (A : Finset Y) :
    ((univ.image f)∩A).card ≤ (univ.filter (fun i => f i ∈ A)).card := by
  have eq : (univ.image f)∩A = (univ.filter (fun i => f i∈A)).image f := by ext; simp; aesop
  rw [eq]; exact card_image_le

omit [DecidableEq C] in
theorem source_overlap (s : C → Finset I) (inj : Function.Injective s) (nonempty : ∀ i, (s i).Nonempty)
    (q : (I → Fin B) → ℕ) (hH : 0 < H) (qD : ∀ x, q x ≤ D) (cD : Fintype.card C ≤ D)
    (θ c m α : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (c0 : 0 ≤ c) (cm : c ≤ m)
    (a0 : 0 ≤ α) (a1 : α ≤ 1)
    (sparse : ∀ S : Finset C, c*S.card ≤ m*binaryRank (fun i : S => s i.val))
    (A : Finset ℕ) (B' : Finset (Fin H)) (aD : A.card ≤ D) (bD : B'.card ≤ D)
    (small_geo : Real.exp m*((D:ℝ)^2*θ) ≤ α) (small_budget : Real.exp m*((D:ℝ)^2/H) ≤ α) :
    (∑ z : Draw I B H q, if 2 ≤ ((slots s z) ∩ A.disjSum B').card then
      law θ z * Real.exp (c*((slots s z ∩ A.disjSum B').card:ℝ)) else 0) ≤ ((D:ℝ)+1)^2*α^2 := by
  let hit (x : I → Fin B) := univ.filter (fun i => cycleLen x (s i)∈A)
  let d (x : I → Fin B) := binaryRank (fun i : hit x => s i.val)
  have countD (x) : (hit x).card ≤ D := (card_le_univ _).trans cD
  have rd (x) : d x ≤ (hit x).card := by
    unfold d binaryRank
    simpa [Set.finrank] using (finrank_range_le_card (R := ZMod 2) (fun i : hit x => chi (s i.val)))
  let row (x : I → Fin B) : Fin (D+1) := ⟨d x,by have := (rd x).trans (countD x); omega⟩
  let col (x : I → Fin B) (y : Fin (q x) → Fin H) : Fin (D+1) :=
    ⟨(univ.filter (fun i => y i ∈ B')).card,by
      have h := card_le_univ (univ.filter (fun i => y i ∈ B'))
      simp only [Fintype.card_fin] at h; have := qD x; omega⟩
  let ell (z : Draw I B H q) := (slots s z ∩ A.disjSum B').card
  have overlap (z : Draw I B H q) : ell z ≤ (hit z.1).card+(col z.1 z.2).val := by
    have eq : slots s z ∩ A.disjSum B' =
        ((univ.image (fun i => cycleLen z.1 (s i)))∩A).disjSum ((univ.image z.2)∩B') := by
      ext j; cases j <;> simp [slots]
    unfold ell; rw [eq,card_disjSum]
    exact Nat.add_le_add (image_hits _ A) (image_hits z.2 B')
  let a := (D:ℝ)^2*θ
  let b := (D:ℝ)^2/H
  have geo (i : Fin (D+1)) : (∑ x, if row x=i then PackingGeom.weight θ x else 0) ≤ a^i.val := by
    refine le_trans (b := PackingGeom.mass θ (fun x => row x=i)) ?_ ?_
    · apply le_of_eq; convert sum_geom θ (fun x => row x=i) using 1
      apply sum_congr rfl; intro x _; by_cases hx : row x=i <;> simp [hx]
    have bound := hit_family_bound (B := B) (d := i.val) θ h0 h1 s A (fun x => row x=i) (fun x eq => ?_)
    · apply bound.trans; apply pow_le_pow_left₀ (by positivity)
      dsimp [a]; rw [sq]; gcongr
    · let compare : ↥(hit x) ≃ {j : C // cycleLen x (s j) ∈ A} :=
        Equiv.subtypeEquivRight (by intro a; simp [hit])
      have same : d x = binaryRank (fun a : {i : C // cycleLen x (s i)∈A} => s a.val) := by
        unfold d binaryRank
        apply congrArg (fun t : Set (I → ZMod 2) => Module.finrank (ZMod 2) (Submodule.span (ZMod 2) t))
        ext f
        constructor
        · rintro ⟨i,rfl⟩; exact ⟨compare i,rfl⟩
        · rintro ⟨i,rfl⟩; exact ⟨compare.symm i,rfl⟩
      exact (congrArg Fin.val eq).symm.le.trans same.le
  have budget (x) (j : Fin (D+1)) :
      (∑ y, if col x y=j then ((H:ℝ)^q x)⁻¹ else 0) ≤ b^j.val := by
    refine le_trans (b := RateBudget.mass (fun y => col x y=j)) ?_ ?_
    · apply le_of_eq; convert sum_budget (fun y => col x y=j) using 1
      apply sum_congr rfl; intro y _; by_cases hy : col x y=j <;> simp [hy]
    apply (RateBudget.mass_mono (R := fun y => j.val ≤ (col x y).val) (fun _ h => (congrArg Fin.val h).ge)).trans
    apply (RateBudget.overlap_draws (q := q x) hH B').trans
    apply pow_le_pow_left₀ (by positivity)
    unfold b; rw [sq]; gcongr; exact_mod_cast qD x
  have nonneg (z : Draw I B H q) : 0 ≤ law θ z := mul_nonneg (weight_nonneg h0 h1 _) (by positivity)
  apply exponential_sum (law θ) nonneg (fun z => row z.1) (fun z => col z.1 z.2) ell c m a b α
    (by dsimp [a]; positivity) (by dsimp [b]; positivity) a0 a1 small_geo small_budget
  · intro z
    have x := mul_le_mul_of_nonneg_left (show (ell z:ℝ) ≤ (hit z.1).card+(col z.1 z.2).val by exact_mod_cast overlap z) c0
    have y := sparse (hit z.1)
    change _ ≤ m*(d z.1+(col z.1 z.2).val)
    linarith only [x,y,mul_le_mul_of_nonneg_right cm (Nat.cast_nonneg (α := ℝ) (col z.1 z.2).val)]
  · intro z h
    have bound := binary_card_bound (fun i : hit z.1 => s i.val) (inj.comp Subtype.val_injective)
      (fun i => nonempty i.val)
    change Fintype.card ↥(hit z.1) < 2^(d z.1) at bound
    rw [Fintype.card_coe] at bound
    change 2 ≤ d z.1+(col z.1 z.2).val
    by_contra! bad
    have dich : d z.1=0 ∨ d z.1=1 := by omega
    rcases dich with hd|hd <;> simp only [hd,pow_zero,pow_one] at bound <;> have := overlap z <;> omega
  · intro i j
    exact joint_cells (PackingGeom.weight θ) (weight_nonneg h0 h1) (fun x _ => ((H:ℝ)^(q x))⁻¹) row col a b
      (by dsimp [b]; positivity) geo budget i j

end
end DistinctCycleLengths.RateOverlap
