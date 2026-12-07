module
public import DistinctCycleLengths.V2KernelPayment
public import DistinctCycleLengths.V2K14FixedPrescribed

/-! Explicit two-state payments on the tetrahedron and K₃,₃. The
payments are indexed by their seven and fifteen true cycles. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.Subdivision V2K14.Prescribed
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem singleton_generated (i : Fin 5) : Generated (fun s => generator s i) := by
  left; refine ⟨[i],funext (fun s => ?_)⟩
  change generator s i = star (generator s i) identityLabel
  obtain ⟨w,h⟩ := generator s i
  unfold star join identityLabel
  simp only [Label.mk.injEq]; constructor <;> ring

def stateIndex (s : Fin 2) : Bool := decide (s=0)
def cellMass (s : Fin 2) : ℚ := if s=0 then probability else 1-probability

def qLoad {m} (S : Finset (Finset (Fin m))) (g : Finset (Fin m) → Fin 5) (s : Fin 2) (e : Fin m) : ℚ :=
  ∑ c ∈ S, if e ∈ c then (statePair (stateIndex s) (g c)).1 else 0

def qHeight {m} (S : Finset (Finset (Fin m))) (g : Finset (Fin m) → Fin 5) : ℚ :=
  ∑ s : Fin 2, cellMass s * ∑ c ∈ S, (statePair (stateIndex s) (g c)).2

theorem generator_payment {m n : ℕ} (G : Edges m n) (S : Finset (Finset (Fin m)))
    (isCycle : S ⊆ cycles G) (g : Finset (Fin m) → Fin 5)
    (load : ∀ s e, qLoad S g s e = 1) (budget : 2*((m:ℚ)-n+1) ≤ qHeight S g) :
    Coverage G stateMass kernelPaying := by
  let D : Payment G := {
    I := ↥S, finite := inferInstance, edges := Subtype.val,
    valid := fun c => (EarCount.abstract_circuit_iff G _).mpr ((mem_cycles_iff G _).mp (isCycle c.property)),
    unique := Subtype.val_injective, label := fun c s => generator (stateIndex s) (g c.val) }
  refine ⟨D,?_,?_,?_⟩
  · intro s e
    have h := congrArg (fun q : ℚ => (q:ℝ)) (load s e)
    simp only [qLoad,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one] at h
    rw [←sum_coe_sort S (fun c => if e ∈ c then ((statePair (stateIndex s) (g c)).1:ℝ) else 0)] at h
    unfold Payment.load
    convert! h using 2
    rename_i c _
    by_cases he : e ∈ c.val <;> simp [he,D,generator]
  · intro i
    apply Mixture.pure
    right
    have eq : statesOf (D.label i) = (fun s => generator s (g i.val)) := by
      funext s; cases s <;> rfl
    rw [eq]; exact singleton_generated _
  · have h := (Rat.cast_le (K := ℝ)).mpr budget
    push_cast [qHeight] at h
    have eq (s : Fin 2) : (cellMass s:ℝ) = stateMass s := by
      fin_cases s <;> simp [cellMass,stateMass]
    simp_rw [←sum_coe_sort S (fun c => ((statePair (stateIndex _) (g c)).2:ℝ))] at h
    simpa only [D,Payment.Pays,Payment.height,generator,Fintype.card_fin,eq] using h

def tetraSet := (tetraBands.map Prod.fst).toFinset
def k33Set := (k33Bands.map Prod.fst).toFinset
def tetraType (c : Finset (Fin 6)) : Fin 5 := if c.card=3 then 1 else 2
def k33Type (c : Finset (Fin 9)) : Fin 5 := if c.card=4 then 3 else 4

theorem tetra_coverage : Coverage tetra.graph stateMass kernelPaying :=
  generator_payment tetra.graph tetraSet (by rw [tetra_all_cycles]; exact subset_rfl)
    tetraType (by decide +kernel) (by decide +kernel)

theorem k33_coverage : Coverage k33.graph stateMass kernelPaying :=
  generator_payment k33.graph k33Set (by rw [k33_all_cycles]; exact subset_rfl)
    k33Type (by decide +kernel) (by decide +kernel)

end
end DistinctCycleLengths.V2.TwoState.Hull
