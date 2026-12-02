module
public import DistinctCycleLengths.RatePivot
public import Mathlib.FieldTheory.Finiteness

/-! Counting independent hit constraints, without listing the dependent
cycles. All target choices use the actual finite set of labels. -/
@[expose] public section
namespace DistinctCycleLengths.PackingGeom
open Finset Mesh.EarCount
open scoped Classical
noncomputable section
variable {I C : Type*} [DecidableEq I] [Fintype I] [Fintype C] {B d : ℕ}

omit [Fintype I] in
theorem independent_subfamily (s : C → Finset I) (hd : d ≤ binaryRank s) :
    ∃ pick : Fin d → C, LinearIndependent (ZMod 2) (fun i => chi (s (pick i))) := by
  obtain ⟨K,a,inj,span,ind⟩ := exists_linearIndependent' (ZMod 2) (fun i => chi (s i))
  let : Finite K := Finite.of_injective a inj
  let : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = binaryRank s := by rw [← finrank_span_eq_card ind,span,binaryRank]
  let emb : Fin d ↪ K := (Fin.castLEEmb (hd.trans_eq card.symm)).trans (Fintype.equivFin K).symm.toEmbedding
  exact ⟨a ∘ emb,ind.comp emb emb.injective⟩

theorem binary_card_bound (s : C → Finset I) (inj : Function.Injective s) (nonempty : ∀ i, (s i).Nonempty) :
    Fintype.card C < 2^(binaryRank s) := by
  let W := Submodule.span (ZMod 2) (Set.range (fun i => chi (s i)))
  let f (i : C) : W := ⟨chi (s i),Submodule.subset_span ⟨i,rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j eq; apply inj; ext e
    have h := congrFun (congrArg Subtype.val eq) e
    by_cases a : e ∈ s i <;> by_cases b : e ∈ s j <;> simp_all [f,chi]
  have nozero (i) : f i ≠ 0 := by
    obtain ⟨e,he⟩ := nonempty i
    intro h
    have q := congrFun (congrArg Subtype.val h) e
    simp [f,chi,he] at q
  let : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card C < Fintype.card W :=
    Fintype.card_lt_of_injective_not_surjective f hf (fun surj =>
      let ⟨i,eq⟩ := surj 0; nozero i eq)
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card] at hcard
  exact hcard

theorem independent_hit_union (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : C → Finset I)
    (A : Finset ℕ) (P : (I → Fin B) → Prop)
    (witness : ∀ x, P x → ∃ pick : Fin d → C,
      LinearIndependent (ZMod 2) (fun j => chi (s (pick j))) ∧
        ∀ j, cycleLen x (s (pick j)) ∈ A) :
    mass θ P ≤ ((Fintype.card C:ℝ)*A.card*θ)^d := by
  let W := (Fin d → C) × (Fin d → ↥A)
  let event (z : W) (x : I → Fin B) :=
    LinearIndependent (ZMod 2) (fun j => chi (s (z.1 j))) ∧ ∀ j, cycleLen x (s (z.1 j)) = z.2 j
  have sub : ∀ x, P x → ∃ z, event z x := by
    intro x hx; obtain ⟨p,ind,hit⟩ := witness x hx
    exact ⟨⟨p,fun j => ⟨_,hit j⟩⟩,ind,fun _ => rfl⟩
  apply (mass_mono h0 h1 sub).trans
  apply (mass_union h0 h1 event).trans
  calc
    _ ≤ ∑ _z : W, θ^d := by
      apply sum_le_sum; intro z _
      by_cases ok : LinearIndependent (ZMod 2) (fun j => chi (s (z.1 j)))
      · exact (mass_mono h0 h1 (P := event z) (fun _ hx => hx.2)).trans
          (independent_targets θ h0 h1 (s ∘ z.1) ok (fun i => (z.2 i).val))
      · simp [event,mass,ok,pow_nonneg h0]
    _ = _ := by simp [W,mul_pow,mul_assoc]

theorem hit_family_bound (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : C → Finset I)
    (A : Finset ℕ) (P : (I → Fin B) → Prop)
    (rank : ∀ x, P x → d ≤ binaryRank (fun i : {i : C // cycleLen x (s i) ∈ A} => s i.val)) :
    mass θ P ≤ ((Fintype.card C:ℝ)*A.card*θ)^d := by
  apply independent_hit_union θ h0 h1 s A P
  intro x hx
  obtain ⟨p,ind⟩ := independent_subfamily (fun i : {i : C // cycleLen x (s i) ∈ A} => s i.val) (rank x hx)
  exact ⟨fun j => (p j).val,ind,fun j => (p j).property⟩

end
end DistinctCycleLengths.PackingGeom
