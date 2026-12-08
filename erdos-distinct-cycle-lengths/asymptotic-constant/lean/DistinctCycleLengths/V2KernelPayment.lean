module
public import DistinctCycleLengths.V2LabelMixtures
public import DistinctCycleLengths.V2TwoStateReduction

/-! The entropy budget of a kernel gives a two-state payment on its
actual cycles, including cycles whose weight is zero. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.Subdivision
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def stateMass : Fin 2 → ℝ := ![(probability:ℝ),1-probability]
theorem stateMass_sum : ∑ s, stateMass s=1 := by simp [Fin.sum_univ_two,stateMass]
def statesOf (f : Fin 2 → Label) : Pair := fun s => if s then f 0 else f 1
def paying (f : Fin 2 → Label) := Mixture AtomWithSeries (statesOf f)

def kernelPaying (f : Fin 2 → Label) := Mixture Atom (statesOf f)

theorem include_mixture {x : Pair} (h : Mixture Atom x) : Mixture AtomWithSeries x := by
  induction h with
  | pure h => exact .pure (Or.inr h)
  | mix hu hv _ _ hl hr => exact .mix hu hv hl hr

theorem include_kernel {x} (h : kernelPaying x) : paying x := include_mixture h

theorem paying_star (x y : Fin 2 → Label) (hx : kernelPaying x) (hy : kernelPaying y) :
    kernelPaying (fun s => join 2 (16/3) (x s) (y s)) := by
  have eq : statesOf (fun s => join 2 (16/3) (x s) (y s)) = pairJoin 2 (16/3) (statesOf x) (statesOf y) := by
    funext s; cases s <;> rfl
  unfold kernelPaying; rw [eq]; exact star_mixtures hx hy

theorem paying_series : paying (fun _ => seriesLabel) := by
  apply Mixture.pure; left; funext s; cases s <;> rfl

theorem paying_identity : paying (fun _ => identityLabel) := by
  apply Mixture.pure; right; right; left; refine ⟨[],?_⟩; funext s; cases s <;> rfl

theorem state_line (f : Fin 2 → Label) (h : paying f) (t : ℝ) :
    (∑ s, stateMass s*((f s).height-(f s).weight*t)) ≤ hullPrice lines t := by
  have r := mixture_paid h t
  convert r using 1
  simp [Fin.sum_univ_two,stateMass,meanLine,mean,statesOf]
  ring

theorem paying_twoSum (x y : Fin 2 → Label) (hx : paying x) (hy : paying y) :
    paying (fun s => join 1 2 (x s) (y s)) := by
  have eq : statesOf (fun s => join 1 2 (x s) (y s)) = pairJoin 1 2 (statesOf x) (statesOf y) := by
    funext s; cases s <;> rfl
  unfold paying; rw [eq]; exact two_sum_mixtures hx hy

def entropyValue (w : ℝ) := (8/3-kappa)*w-kappa*w*Real.log w/Real.log 2

/-- Ranked graph input to the high-rank induction. The edges of each
indexed cycle belong to the original graph. -/
theorem kernel_payment_of_weights {m n : ℕ} (G : Edges m n) (w : ↥(cycles G) → ℝ)
    (pos : ∀ i, 0 ≤ w i) (load : ∀ e : Fin m, (∑ i, if e ∈ i.val then w i else 0)=1)
    (height : 2*((m:ℝ)-n+1) ≤ alpha*∑ i, entropyValue (w i)) : Coverage G stateMass kernelPaying := by
  let D : Payment G := {
    I := ↥(cycles G), finite := inferInstance, edges := Subtype.val,
    valid := fun i => (EarCount.abstract_circuit_iff G i.val).mpr ((mem_cycles_iff G i.val).mp i.property),
    unique := Subtype.val_injective, label := fun i _ => ⟨w i,kernelHeight (w i)⟩ }
  refine ⟨D,?_,?_,?_⟩
  · intro s e
    simpa only [D,Payment.load] using load e
  · intro i
    change Mixture Atom (statesOf (fun _ => ⟨w i,kernelHeight (w i)⟩))
    rw [show statesOf (fun _ => ⟨w i,kernelHeight (w i)⟩) = (fun _ => ⟨w i,kernelHeight (w i)⟩) from funext (fun s => by cases s <;> rfl)]
    apply Mixture.pure
    rcases eq_or_lt_of_le (pos i) with hi|hi
    · left; rw [←hi]; funext s; change (⟨0,kernelHeight 0⟩:Label) = ⟨0,0⟩; simp [kernelHeight]
    · exact Or.inr (kernel_generated hi)
  · change 2*((Fintype.card (Fin m):ℝ)-Fintype.card (Fin n)+1) ≤ ∑ s, stateMass s*(∑ i, kernelHeight (w i))
    rw [←sum_mul,stateMass_sum,one_mul]
    simpa only [Fintype.card_fin,kernelHeight,entropyValue,mul_sum] using height

theorem of_kernel_weights {m n : ℕ} (G : Edges m n) (w : ↥(cycles G) → ℝ)
    (pos : ∀ i, 0 ≤ w i) (load : ∀ e : Fin m, (∑ i, if e ∈ i.val then w i else 0)=1)
    (height : 2*((m:ℝ)-n+1) ≤ alpha*∑ i, entropyValue (w i)) : Coverage G stateMass paying := by
  obtain ⟨D,hl,ha,hp⟩ := kernel_payment_of_weights G w pos load height
  exact ⟨D,hl,fun i => include_kernel (ha i),hp⟩

end
end DistinctCycleLengths.V2.TwoState.Hull
