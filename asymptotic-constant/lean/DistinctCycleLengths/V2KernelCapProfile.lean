module
public import DistinctCycleLengths.V2KernelThreeCutCharacters
public import DistinctCycleLengths.V2KernelTwoSumSource

/-! Normalized odd weight in each class of a genuine cubic cap. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.CutCharacter
open Finset Mesh.EarCount ThreeCut ThreeCut.CapPayment
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem opposite_bit (p x : ZMod 2) (hp : p≠0) : x+p≠0 ↔ x=0 := by decide +revert

local instance (priority := 3000) memberFintype {A W : Type} {j : A → W × W} {u : Fin 3 → W}
    (R : Payment (cap j u)) (k : Option (Fin 3)) : Fintype (Member R k) := (rows R 0).finite k
variable {E V : Type} [DecidableEq E] {g : E → V × V} {u : Fin 3 → V}
variable (P : Payment (cap g u)) (s : Fin 2) (ξ : Finset (E ⊕ Fin 3) → ZMod 2)

def raw (k : Option (Fin 3)) : ℝ :=
  ∑ i : Member P k, if ξ (P.edges i.val) ≠ 0 then (P.label i.val s).weight else 0

def profile (k : Fin 3) : ℝ := 2*raw P s ξ (some k)

def tagBit (tag : Fin 3 → ZMod 2) (k : Fin 3) : Bool := decide (portChar tag (ports (some k))≠0)

theorem marginal (src : SourceConditions P) (k : Fin 3) :
    (∑ i : Member P (some k), (P.label i.val s).weight) = 1/2 :=
  (rows P s).half (fun e => (port P s e).trans (src.unit s _)) k

theorem profile_bounds (src : SourceConditions P) (k : Fin 3) : profile P s ξ k ∈ Set.Icc (0:ℝ) 1 := by
  have lo : 0 ≤ raw P s ξ (some k) := sum_nonneg fun i _ => by split <;> first | exact (src.bounds ..).1 | rfl
  have hi : raw P s ξ (some k) ≤ 1/2 := by
    rw [←marginal P s src k]
    exact sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact (src.bounds ..).1
  constructor <;> unfold profile <;> linarith

theorem old_nonneg (src : SourceConditions P) : 0 ≤ raw P s ξ none :=
  sum_nonneg fun i _ => by split <;> first | exact (src.bounds ..).1 | rfl

omit [DecidableEq E] in
private theorem recover_ports {k : Option (Fin 3)} (i : Member P k) :
    (P.edges i.val).toRight = ports k := by rw [←recover P i,toRight_disjSum]

theorem twisted_mass (src : SourceConditions P) (tag : Fin 3 → ZMod 2) :
    (∑ i, if twist ξ tag (P.edges i)≠0 then (P.label i s).weight else 0) =
    raw P s ξ none + (∑ k, if tagBit tag k then 1-profile P s ξ k else profile P s ξ k)/2 := by
  rw [←partition P,Fintype.sum_option]
  have old (i : Member P none) : twist ξ tag (P.edges i.val) = ξ (P.edges i.val) := by
    simp [twist,recover_ports P i,ports,twist_ports]
  simp_rw [old]
  change raw P s ξ none + _ = _
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro k _
  let p := portChar tag (ports (some k))
  have eq (i : Member P (some k)) : twist ξ tag (P.edges i.val)=ξ (P.edges i.val)+p := by
    simp [twist,recover_ports P i,p]
  simp_rw [eq]
  by_cases zp : p=0
  · have bt : tagBit tag k=false := by change decide (p≠0)=_; simp [zp]
    simp only [bt,Bool.false_eq_true,ite_false,zp,add_zero,profile,raw]
    ring
  · have bt : tagBit tag k=true := by change decide (p≠0)=_; simp [zp]
    have opposite (x : ZMod 2) : x+p≠0 ↔ x=0 := by
      exact opposite_bit p x zp
    have item (i : Member P (some k)) :
        (if ξ (P.edges i.val)+p≠0 then (P.label i.val s).weight else 0) =
        (P.label i.val s).weight - (if ξ (P.edges i.val)≠0 then (P.label i.val s).weight else 0) := by
      by_cases h : ξ (P.edges i.val)=0 <;> simp [opposite,h,zp]
    simp_rw [item]
    rw [sum_sub_distrib,marginal P s src k]
    simp only [bt,ite_true,profile,raw]
    ring

theorem cap_odd (src : SourceConditions P) (add : GlobalCharacter ξ)
    (nz : NontrivialCharacter (cap g u) ξ) :
    1 ≤ ∑ i,if ξ (P.edges i)≠0 then (P.label i s).weight else 0 := by
  apply (src.odd s ξ (fun S T _ _ => add S T) nz).trans_eq
  exact sum_congr rfl fun i _ => by by_cases h : ξ (P.edges i)=0 <;> simp [h]

theorem usable_twists (src : SourceConditions P) (add : GlobalCharacter ξ)
    (nz : ∀ tag, NontrivialCharacter (cap g u) (twist ξ tag)) :
    allThreePortTwists (raw P s ξ none) (profile P s ξ) := by
  intro b even
  let tag := fun j : Fin 3 => if b j then (1:ZMod 2) else 0
  have eq (k) : tagBit tag k=b k := by
    unfold tagBit tag
    rw [prescribed_twist b even k]
    cases b k <;> simp
  have h := cap_odd P s _ src (twist_global add tag) (nz tag)
  rw [twisted_mass P s ξ src tag] at h
  simpa only [eq] using h

/-- If a twist vanishes on all cap circulations, its untwisted parity
is constant on each port class. -/
theorem boundary_profile (src : SourceConditions P) (tag : Fin 3 → ZMod 2)
    (vanish : ¬NontrivialCharacter (cap g u) (twist ξ tag)) :
    ∀ k,profile P s ξ k = boundaryPortMass (tagBit tag k) := by
  intro k
  have val (i : Member P (some k)) : ξ (P.edges i.val)=portChar tag (ports (some k)) := by
    have z : twist ξ tag (P.edges i.val)=0 := by
      by_contra ne
      exact vanish ⟨_,(P.valid i.val).2.1,ne⟩
    rw [twist,recover_ports P i] at z
    exact add_right_cancel (z.trans (ZModModule.add_self _).symm)
  unfold profile raw
  simp_rw [val]
  by_cases z : portChar tag (ports (some k))=0
  · simp [z,tagBit,boundaryPortMass]
  · simp [z,tagBit,boundaryPortMass,marginal P s src k]

end
end DistinctCycleLengths.V2.TwoState.Hull.CutCharacter
