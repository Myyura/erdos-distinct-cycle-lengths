module
public import DistinctCycleLengths.RootedSplit
public import DistinctCycleLengths.RootedRigidBase
public import DistinctCycleLengths.RootedSmallBase

/-! Every finite loopless network whose marked closure is a block has a
finite rooted expansion into parallel, series and simple rigid nodes. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] {g : I→X×X}

theorem parse_tree (tree : TwoSumTree g) : BiconnectedOn g univ univ →
    (∀i,(g i).1≠(g i).2) → HoleRule g := by
  induction tree with
  | small bi size complete =>
    intro _ hl
    exact small_hole_rule _ hl bi size complete
  | rigid bi strong =>
    intro _ hl
    exact rigid_hole_rule _ hl bi strong
  | split D l r left right =>
    intro bi nl
    exact split_hole_rule D bi (left (D.children bi).1 (D.skeleton_loopless nl))
      (right (D.children bi).2 (D.flip.skeleton_loopless nl))

theorem network_parsed (u v : X) (ne : u≠v) (hc : Whole g) (nl : ∀e,(g e).1≠(g e).2)
    (bi : BiconnectedOn (markedClosure g u v) univ univ) : Nonempty (Parsed g u v) := by
  let S := markedClosure g u v
  have hnl (e : Option I) : (S e).1≠(S e).2 := by cases e with
    | none => exact ne
    | some a => exact nl a
  have rule := parse_tree (two_sum_decomposition bi) bi hnl
  let U := Parsed.single (g:=unitNetwork.{0,0}) unit_whole
    (fun _ => Sum.inl_injective.ne (by decide)) unit_closed (by simp) (by simp)
  have out := rule.fill g u v (fun _ => unitNetwork.{0,0}) hc (fun _ => ⟨U⟩)
  exact ⟨out.some.transport (trivialExpansion g) rfl rfl⟩

variable {A W : Type} (G : A→External W×External W)

def oneSkeleton : Edges 1 2 := fun _ => (0,1)
def flattenOne : (Fin 2 ⊕ Private (fun _ : Fin 1 => W)) ≃ External W where
  toFun
    | .inl i => .inl (decide (i≠0))
    | .inr ⟨_,w⟩ => .inr w
  invFun
    | .inl false => .inl 0
    | .inl true => .inl 1
    | .inr w => .inr ⟨0,w⟩
  left_inv := by rintro (i|⟨j,w⟩); fin_cases i <;> rfl; fin_cases j; rfl
  right_inv := by rintro (b|w); cases b <;> rfl; rfl

def oneChildIso : EndpointIso (expand oneSkeleton (fun _ => G)) G where
  edge := {
    toFun := Sigma.snd
    invFun := fun a => ⟨0,a⟩
    left_inv := by rintro ⟨i,a⟩; fin_cases i; rfl
    right_inv := fun _ => rfl }
  vertex := flattenOne
  incidence := by
    rintro ⟨i,a⟩
    have pin (w : External W) : flattenOne (port oneSkeleton i w)=w := by
      rcases w with b|v
      · cases b <;> rfl
      · rfl
    exact Prod.ext (pin _) (pin _)

def Parsed.exactRoot (N : Network) (Q : Parsed N.graph (.inl false) (.inl true)) : Realization N := by
  let L := (oneChildIso Q.net.graph).trans Q.iso
  let c : Fin 1 → Network := fun _ => Q.net
  let f : NodeCore N c := {
    n := 2
    graph := oneSkeleton
    left := 0
    right := 1
    distinct := by decide
    shape := .parallel (fun _ => Or.inl rfl)
    expansion := L
    first := Q.first
    last := Q.last }
  exact Realization.graft (fun _ => Q.realization) f

theorem network_realization (N : Network) : Nonempty (Realization N) :=
  ⟨Parsed.exactRoot N (network_parsed _ _ (by simp) N.connected N.loopless N.closed).some⟩

end DistinctCycleLengths.NetworkBudget
end
