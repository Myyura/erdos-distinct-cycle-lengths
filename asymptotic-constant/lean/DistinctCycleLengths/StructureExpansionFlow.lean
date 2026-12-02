module
public import DistinctCycleLengths.StructureOpenTransfer

/-! A two-terminal flow in a network expansion restricts to a flow in
every child. Its terminal parities form a flow on the skeleton. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount
open scoped Classical
variable {I X : Type*} [Fintype I] {B W : I→Type*} [∀i,Fintype (B i)]
variable (g : I→X×X) (N : (i:I)→B i→External (W i) × External (W i))

def privateFiber (s : Finset (Private B)) (i : I) := univ.filter (fun e => (⟨i,e⟩ : Private B)∈s)

omit [Fintype I] in
@[simp] theorem mem_privateFiber {s : Finset (Private B)} {i : I} {b : B i} :
    b∈privateFiber s i ↔ (⟨i,b⟩ : Private B)∈s := by simp [privateFiber]

theorem expandMoment (s : Finset (Private B)) (c : X ⊕ Private W → ZMod 2) :
    moment (expand g N) s c = ∑ i,moment (N i) (privateFiber s i) (c ∘ port g i) := by
  have eq : univ.sigma (privateFiber s)=s := by ext ⟨i,b⟩; simp
  conv_lhs => rw [←eq]
  simp [moment,expand,onEnds,sum_sigma]

def Pole {Y : Type*} : External Y → ZMod 2
  | .inl true => 1
  | _ => 0

def coefficient (s : Finset (Private B)) (i : I) := moment (N i) (privateFiber s i) Pole

private theorem moment_zero_poles {E Y : Type*} (h : E→External Y × External Y) (t : Finset E)
    (zero : ∀ c : External Y→ZMod 2,c (.inl false)=0 → c (.inl true)=0 → moment h t c=0) :
    Flow h (.inl false) (.inl true) t (moment h t Pole) := by
  intro c
  let z := c (.inl false)+c (.inl true)
  let f (v) := c v+c (.inl false)+z*Pole v
  have zz : moment h t f=0 := zero f (by simp [f,Pole,ZModModule.add_self])
    (by simp [f,Pole,z,ZModModule.add_self,add_comm])
  have identity : moment h t f=moment h t c+z*moment h t Pole := by
    simp only [moment,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro e _
    dsimp [f]
    rw [mul_add]
    have x := ZModModule.add_self (c (.inl false))
    linear_combination x
  rw [identity] at zz
  have eq := congrArg (fun a => a+z*moment h t Pole) zz
  simpa only [add_assoc,ZModModule.add_self,add_zero,zero_add,mul_comm] using eq

private def privateTest (i : I) (c : W i→ZMod 2) : X ⊕ Private W → ZMod 2
  | .inl _ => 0
  | .inr ⟨j,w⟩ => if eq : j=i then c (eq ▸ w) else 0

omit [Fintype I] in
private theorem test_self (i : I) (c : External (W i)→ZMod 2) (z0 : c (.inl false)=0) (z1 : c (.inl true)=0) :
    privateTest (X:=X) i (fun w => c (.inr w)) ∘ port g i = c := by
  funext p
  rcases p with (_|_)|w <;> simp_all [privateTest,port]

omit [Fintype I] in
private theorem test_other (i j : I) (ne : j≠i) (c : W i→ZMod 2) :
    privateTest (X:=X) i c ∘ port g j = 0 := by
  funext p
  rcases p with (_|_)|w <;> simp [privateTest,port,ne]

variable (u v : X)
theorem expansion_flow_iff (s : Finset (Private B)) (p : ZMod 2) : Flow (expand g N) (.inl u) (.inl v) s p ↔
    (∀ i,Flow (N i) (.inl false) (.inl true) (privateFiber s i) (coefficient N s i)) ∧
    (∀ c : X→ZMod 2,∑ i,coefficient N s i*(c (g i).1+c (g i).2)=p*(c u+c v)) := by
  constructor
  · intro f
    have childFlow (i) : Flow (N i) (.inl false) (.inl true) (privateFiber s i) (coefficient N s i) := by
      apply moment_zero_poles
      intro c h0 h1
      have z := f (privateTest (X:=X) i (fun w => c (.inr w)))
      rw [expandMoment, sum_eq_single i (fun j _ ne => by rw [test_other _ _ _ ne]; simp [moment]) (by simp),
        test_self _ _ _ h0 h1] at z
      simpa [privateTest] using z
    refine ⟨childFlow,?_⟩
    intro c
    let h : X⊕Private W→ZMod 2 := Sum.elim c (fun _ => 0)
    have z := f h
    rw [expandMoment] at z
    simp_rw [fun i => childFlow i (h ∘ port g i)] at z
    exact z
  · rintro ⟨childFlow,parentFlow⟩ c
    rw [expandMoment]
    simp_rw [fun i => childFlow i (c ∘ port g i)]
    exact parentFlow (c ∘ Sum.inl)

end DistinctCycleLengths.Structure
