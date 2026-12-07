module
public import DistinctCycleLengths.V2PaymentTransport
public import DistinctCycleLengths.V2TwoSumPayment

/-! The elementary single-cycle and three-road payments, on actual graph
edges. The two-vertex presentations are independent of ordering. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def singleLabel : Fin 2 → Label := fun _ => ⟨1,2⟩
def thetaLabel : Fin 2 → Label := fun _ => ⟨1/2,4/3⟩

theorem one_cycle {E V : Type} [Fintype E] [Fintype V] (g : E → V × V)
    (actual : Circuit g univ) (rank : Fintype.card E ≤ Fintype.card V)
    (μ : Fin 2 → ℝ) (prob : ∑ s,μ s=1) {A : (Fin 2 → Label) → Prop} (allow : A singleLabel) :
    Coverage g μ A := by
  let D : Payment g := ⟨Unit,inferInstance,fun _ => univ,fun _ => actual,fun _ _ _ => Subsingleton.elim ..,
    fun _ => singleLabel⟩
  refine ⟨D,fun s e => by simp [D,Payment.load,singleLabel],fun _ => allow,?_⟩
  have r : (Fintype.card E:ℝ) ≤ Fintype.card V := by exact_mod_cast rank
  simp only [Payment.Pays,Payment.height,D,singleLabel,Fintype.sum_unique,←sum_mul,prob,one_mul]
  linarith only [r]

def roads (m : ℕ) : Edges m 2 := fun _ => (0,1)

theorem two_roads (μ : Fin 2 → ℝ) (prob : ∑ s,μ s=1) {A : (Fin 2 → Label) → Prop}
    (allow : A singleLabel) : Coverage (roads 2) μ A := by
  apply one_cycle _ _ (by simp) μ prob allow
  apply (abstract_circuit_iff ..).mpr
  apply (mem_cycles_iff ..).mp
  decide

theorem three_roads (μ : Fin 2 → ℝ) (prob : ∑ s,μ s=1) {A : (Fin 2 → Label) → Prop}
    (allow : A thetaLabel) : Coverage (roads 3) μ A := by
  let D : Payment (roads 3) := {
    I := Fin 3
    finite := inferInstance
    edges := univ.erase
    valid := by
      intro i
      apply (abstract_circuit_iff ..).mpr
      apply (mem_cycles_iff ..).mp
      fin_cases i <;> decide
    unique := fun i j eq => by
      by_contra different
      have h : i∈(univ : Finset (Fin 3)).erase j := mem_erase.mpr ⟨different,mem_univ _⟩
      rw [←eq] at h
      exact (notMem_erase i univ) h
    label := fun _ => thetaLabel }
  refine ⟨D,?_,fun _ => allow,?_⟩
  · intro s e
    have calc_load : D.load s e = ∑ i : Fin 3, if e∈univ.erase i then (1/2:ℝ) else 0 := by
      unfold Payment.load
      apply sum_congr rfl
      intro i _
      by_cases hit : e∈univ.erase i <;> simp [D,hit,thetaLabel]
    rw [calc_load]
    fin_cases e <;> norm_num [Fin.sum_univ_succ]
  · have budget : D.height=fun _ => 4 := by
      funext s
      change (∑ _i : Fin 3, (4/3:ℝ))=4
      norm_num
    simp only [Payment.Pays,budget,←sum_mul,prob,one_mul,Fintype.card_fin]
    norm_num

variable {E V : Type} [Fintype E] [Fintype V] (g : E → V × V)
theorem roads_relabelling (m : ℕ) (e : Fintype.card E=m) (v : Fintype.card V=2)
    (nl : ∀ a,(g a).1 ≠ (g a).2) : Nonempty (Relabelling g (roads m)) := by
  let vert := Fintype.equivFinOfCardEq v
  refine ⟨⟨Fintype.equivFinOfCardEq e,vert,?_⟩⟩
  intro a
  have diff := vert.injective.ne (nl a)
  generalize eq₁ : vert (g a).1=b at diff
  generalize eq₂ : vert (g a).2=c at diff
  change (vert (g a).1,vert (g a).2)=((0,1):Fin 2 × Fin 2) ∨
    (vert (g a).1,vert (g a).2)=((1,0):Fin 2 × Fin 2)
  rw [eq₁,eq₂]
  fin_cases b <;> fin_cases c <;> simp_all

def triangle : Edges 3 3 := ![(0,1),(1,2),(2,0)]

theorem triangle_payment (μ : Fin 2 → ℝ) (prob : ∑ s,μ s=1) {A : (Fin 2 → Label) → Prop}
    (allow : A singleLabel) : Coverage triangle μ A := by
  apply one_cycle _ _ (by simp) μ prob allow
  apply (abstract_circuit_iff ..).mpr
  apply (mem_cycles_iff ..).mp
  decide

end
end DistinctCycleLengths.V2.TwoState
