module
public import DistinctCycleLengths.StationSupport

/-! In an even edge set, the boundary of each private station is
supported on its two terminals. The only possible nonzero boundary has
both terminal entries equal to one. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset TwoTrees Mesh.EarCount
open scoped Classical
variable {A V I : Type*} {B W : I → Type*}

def putEdge (j : I) : B j ↪ OutE A B where
  toFun b := .inr ⟨j,b⟩
  inj' := by intro b c eq; simpa using eq

noncomputable def fiber (s : Finset (OutE A B)) (j : I) [Fintype (B j)] :
    Finset (B j) := univ.filter (fun b => putEdge j b ∈ s)

@[simp] theorem mem_fiber {s : Finset (OutE A B)} {j : I} [Fintype (B j)] {b : B j} :
    b ∈ fiber s j ↔ putEdge j b ∈ s := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

variable [DecidableEq I]
def belongs (j : I) : OutE A B → Prop
  | .inl _ => False
  | .inr z => z.1=j

omit [DecidableEq I] in
theorem fiber_map [∀ i,Fintype (B i)] (j : I) (s : Finset (OutE A B)) :
    (fiber s j).map (putEdge j) = s.filter (belongs j) := by
  classical
  ext e
  rcases e with a|⟨i,b⟩
  · simp [putEdge,belongs]
  · constructor
    · intro h
      obtain ⟨a,ha,hz⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨hz ▸ (mem_filter.mp ha).2,by rw [← hz]; rfl⟩
    · intro h
      obtain ⟨he,hi⟩ := mem_filter.mp h
      change i=j at hi
      subst i
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

variable (tree : A → V × V) (site : I → V)
variable (station : (i : I) → B i → External (W i) × External (W i))

private def liftPotential (j : I) (x : External (W j) → ZMod 2) : OutV V W → ZMod 2
  | .inl _ => 0
  | .inr ⟨i,b⟩ => if h : i=j then x (.inr (h ▸ b)) + x (.inl false) else 0

private theorem lift_ports (j : I) (x : External (W j) → ZMod 2) (agree : x (.inl false)=x (.inl true))
    (p : External (W j)) : liftPotential j x (outPort site j p) = x p + x (.inl false) := by
  rcases p with b|w
  · cases b <;> simp [liftPotential,outPort,agree,ZModModule.add_self]
  · simp [liftPotential,outPort]

private theorem lift_other (j i : I) (ne : i≠j) (x : External (W j) → ZMod 2)
    (p : External (W i)) : liftPotential j x (outPort site i p) = 0 := by
  rcases p with b|w
  · cases b <;> rfl
  · simp [liftPotential,outPort,ne]

omit [DecidableEq I] in
private theorem moment_put (j : I) (t : Finset (B j)) (x : OutV V W → ZMod 2) :
    moment (collapsed tree site station) (t.map (putEdge j)) x =
    moment (station j) t (x ∘ outPort site j) := by simp [moment,putEdge,collapsed,onEnds]

omit [DecidableEq I] in
theorem put_circulation (j : I) {t : Finset (B j)} (h : Circulation (station j) t) :
    Circulation (collapsed tree site station) (t.map (putEdge j)) := fun x =>
  (moment_put tree site station j t x).trans (h _)

theorem local_agreement [∀ i,Fintype (B i)] {s : Finset (OutE A B)} (j : I)
    (ev : Circulation (collapsed tree site station) s) (x : External (W j) → ZMod 2)
    (agree : x (.inl false)=x (.inl true)) : moment (station j) (fiber s j) x = 0 := by
  classical
  let X := liftPotential (V:=V) j x
  have sum : moment (collapsed tree site station) ((fiber s j).map (putEdge j)) X = moment (station j) (fiber s j) x := by
    rw [moment_put]
    unfold moment
    apply sum_congr rfl
    intro e _
    simp only [X,Function.comp_apply,lift_ports site j x agree]
    have z := ZModModule.add_self (x (.inl false))
    abel_nf at z ⊢
    rw [z,zero_add]
  rw [← sum,fiber_map]
  apply Eq.trans _ (ev X)
  simp only [moment,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rcases e with a|⟨i,b⟩
  · simp [X,belongs,collapsed,onEnds,liftPotential]
  · by_cases eq : i=j
    · simp [belongs,eq]
    · simp [belongs,eq,X,collapsed,onEnds,lift_other site j i eq]

private theorem moment_add {E U : Type*} (g : E → U × U) (s : Finset E) (x y : U → ZMod 2) :
    moment g s (x+y) = moment g s x + moment g s y := by
  simp only [moment,Pi.add_apply,← sum_add_distrib]; apply sum_congr rfl; intro _ _; ac_rfl

/-- A station either has zero boundary or has the boundary of a terminal path. -/
theorem boundary_dichotomy [∀ i,Fintype (B i)] {s : Finset (OutE A B)} (j : I)
    (ev : Circulation (collapsed tree site station) s) :
    Circulation (station j) (fiber s j) ∨ ∀ x, moment (station j) (fiber s j) x =
      x (.inl false)+x (.inl true) := by
  let b : External (W j) → ZMod 2 := fun z => match z with
    | .inl true => 1
    | _ => 0
  have dich (z : ZMod 2) : z=0 ∨ z=1 := by decide +revert
  have eval (x : External (W j) → ZMod 2) (diff : x (.inl false) ≠ x (.inl true)) :
      moment (station j) (fiber s j) x = moment (station j) (fiber s j) b := by
    have eq : (x+b) (.inl false) = (x+b) (.inl true) := by
      rcases dich (x (.inl false)) with h|h <;> rcases dich (x (.inl true)) with q|q <;>
        simp_all [b,Pi.add_apply,show (1:ZMod 2)+1=0 by decide]
    have h := local_agreement tree site station j ev (x+b) eq
    rw [moment_add] at h
    have z := ZModModule.add_self (moment (station j) (fiber s j) b)
    exact add_right_cancel (h.trans z.symm)
  rcases dich (moment (station j) (fiber s j) b) with zero|one
  · left; intro x
    by_cases eq : x (.inl false)=x (.inl true)
    · exact local_agreement tree site station j ev x eq
    · exact (eval x eq).trans zero
  · right; intro x
    by_cases eq : x (.inl false)=x (.inl true)
    · rw [local_agreement tree site station j ev x eq,eq,ZModModule.add_self]
    · rw [eval x eq,one]
      rcases dich (x (.inl false)) with h|h <;> rcases dich (x (.inl true)) with q|q <;> simp_all

end DistinctCycleLengths.Stations
