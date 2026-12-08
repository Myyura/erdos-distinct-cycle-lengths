module
public import DistinctCycleLengths.V2KernelCapProfile

/-! Full cycle-space character loads for the real cycle families
assembled across a three-edge cut. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh.EarCount ThreeCut ThreeCut.CapPayment CutCharacter
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance (priority := 3000) memberFintype {A W : Type} {g : A → W × W} {u : Fin 3 → W}
    (R : Payment (cap g u)) (k : Option (Fin 3)) : Fintype (Member R k) := (rows R 0).finite k

variable {E A V X : Type} [DecidableEq E] [DecidableEq A] {g : E → V × V} {h : A → X × X}
  {u : Fin 3 → V} {v : Fin 3 → X}
variable (L : Payment (cap g u)) (R : Payment (cap h v))
variable (sl : SourceConditions L) (sr : SourceConditions R)

private theorem odd_bits (a b : ZMod 2) : a+b ≠ 0 ↔ decide (a≠0) ≠ decide (b≠0) := by decide +revert

include sl sr in
private theorem three_cut_mass (s : Fin 2) (ψ : Finset (CutCharacter.Joined (E:=E) (A:=A)) → ZMod 2)
    (ag : GlobalCharacter ψ) :
    (∑ i : (ThreeCut.assemble L R).I, if ψ ((ThreeCut.assemble L R).edges i)≠0
      then ((ThreeCut.assemble L R).label i s).weight else 0) =
    raw L s (ψ ∘ leftLift) none + raw R s (ψ ∘ rightLift) none +
      (∑ k,xorProbability (profile L s (ψ ∘ leftLift) k) (profile R s (ψ ∘ rightLift) k))/2 := by
  let α := ψ ∘ (leftLift (E:=E) (A:=A))
  let β := ψ ∘ (rightLift (E:=E) (A:=A))
  let lr := rows L s
  let rr := rows R s
  have parity (k) (i : Member L (some k)) (j : Member R (some k)) :
      ψ (splice (L.edges i.val).toLeft (R.edges j.val).toLeft (ports (some k))) =
      α (L.edges i.val)+β (R.edges j.val) := by
    rw [CutCharacter.split ag]
    simp only [α,β,Function.comp_apply,recover L i,recover R j]
  have left (i : Member L none) :
      ψ (splice (L.edges i.val).toLeft (∅ : Finset A) ∅) = α (L.edges i.val) := by
    have pt : (L.edges i.val).toRight=∅ := by
      rw [←recover L i,toRight_disjSum]; rfl
    simp only [α,Function.comp_apply,leftLift,pt]
  have right (j : Member R none) :
      ψ (splice (∅ : Finset E) (R.edges j.val).toLeft ∅) = β (R.edges j.val) := by
    rfl
  have cross (k : Fin 3) :
      (∑ i : Member L (some k),∑ j : Member R (some k),
        if α (L.edges i.val) + β (R.edges j.val) ≠ 0 then
          2*(L.label i.val s).weight*(R.label j.val s).weight else 0) =
      xorProbability (profile L s α k) (profile R s β k)/2 := by
    let x (i : Member L (some k)) := (L.label i.val s).weight
    let y (j : Member R (some k)) := (R.label j.val s).weight
    let a (i : Member L (some k)) := decide (α (L.edges i.val)≠0)
    let b (j : Member R (some k)) := decide (β (R.edges j.val)≠0)
    have eq := portClass_odd_load x y a b (by norm_num : (0:ℝ)<1/2)
      (marginal L s sl k) (marginal R s sr k)
    simp only [a,b,x,y,decide_eq_true_eq,div_div_eq_mul_div] at eq
    simp_rw [odd_bits]
    simpa [profile,raw,mul_assoc,mul_left_comm,mul_comm,div_eq_mul_inv] using eq
  change (∑ i : Rows.JoinedIndex (rows L 0) (rows R 0),if ψ (Rows.edges (rows L 0) (rows R 0) i)≠0
    then (Rows.value lr rr i).weight else 0) = _
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,Rows.edges,Rows.value,
    CapPayment.rows,lr,rr,join,parity,left,right]
  simp_rw [cross]
  rw [←sum_div]
  dsimp only [raw,α,β]
  ring

private theorem bitLeft (b : Bool) (p : ℝ) :
    xorProbability (boundaryPortMass b) p = if b then 1-p else p := by
  cases b <;> simp [xorProbability,boundaryPortMass]

private theorem bitRight (p : ℝ) (b : Bool) :
    xorProbability p (boundaryPortMass b) = if b then 1-p else p := by
  cases b <;> simp [xorProbability,boundaryPortMass]

include sl sr in
private theorem parent_three_odd [Fintype E] [Fintype A] (s : Fin 2) (χ : Finset (CutCharacter.Joined (E:=E) (A:=A)) → ZMod 2)
    (lc : Character (joined g h u v) χ) (nz : NontrivialCharacter (joined g h u v) χ) :
    1 ≤ ∑ i : (ThreeCut.assemble L R).I, if χ ((ThreeCut.assemble L R).edges i)≠0
      then ((ThreeCut.assemble L R).label i s).weight else 0 := by
  obtain ⟨ψ,ag,agree⟩ := extend_character _ lc
  let P := ThreeCut.assemble L R
  have align (i : P.I) : χ (P.edges i)=ψ (P.edges i) := (agree _ (P.valid i).2.1).symm
  change 1 ≤ ∑ i:P.I,if χ (P.edges i)≠0 then (P.label i s).weight else 0
  simp_rw [align]
  rw [three_cut_mass L R sl sr s ψ ag]
  let α := ψ ∘ (leftLift (E:=E) (A:=A))
  let β := ψ ∘ (rightLift (E:=E) (A:=A))
  have ak : GlobalCharacter α := left_global ag
  have bk : GlobalCharacter β := right_global ag
  have survives (tag : Fin 3 → ZMod 2) : NontrivialCharacter (cap g u) (twist α tag) ∨
      NontrivialCharacter (cap h v) (twist β tag) := by
    by_contra! neither
    obtain ⟨T,ev,odd⟩ := nz
    let l := T.toLeft.toLeft
    let r := T.toLeft.toRight
    let k := T.toRight
    have eq : splice l r k = T := by simp [splice,l,r,k,toLeft_disjSum_toRight]
    have sep := (ThreeCut.circulation_iff g h u v l r k).mp (eq.symm ▸ ev)
    have sideL : twist α tag (l.disjSum k)=0 := by
      by_contra bad; exact neither.1 ⟨_,sep.1,bad⟩
    have sideR : twist β tag (r.disjSum k)=0 := by
      by_contra bad; exact neither.2 ⟨_,sep.2,bad⟩
    simp only [twist,toRight_disjSum] at sideL sideR
    have al : α (l.disjSum k)=portChar tag k := add_right_cancel (sideL.trans (ZModModule.add_self _).symm)
    have br : β (r.disjSum k)=portChar tag k := add_right_cancel (sideR.trans (ZModModule.add_self _).symm)
    apply odd
    rw [←agree _ ev,←eq,CutCharacter.split ag]
    exact (congrArg₂ (·+·) al br).trans (ZModModule.add_self _)
  change 1≤raw L s α none + raw R s β none + (∑ k,xorProbability (profile L s α k) (profile R s β k))/2
  by_cases allL : ∀ tag,NontrivialCharacter (cap g u) (twist α tag)
  · by_cases allR : ∀ tag,NontrivialCharacter (cap h v) (twist β tag)
    · exact threeSum_character_load (profile_bounds L s α sl) (profile_bounds R s β sr)
        (usable_twists L s α sl ak allL) (usable_twists R s β sr bk allR)
    · push Not at allR
      obtain ⟨tag,miss⟩ := allR
      simp_rw [boundary_profile R s β sr tag miss,bitRight]
      have bound := cap_odd L s _ sl (twist_global ak tag) (allL tag)
      rw [twisted_mass L s α sl tag] at bound
      linarith only [bound,old_nonneg R s β sr]
  · push Not at allL
    obtain ⟨tag,miss⟩ := allL
    simp_rw [boundary_profile L s α sl tag miss,bitLeft]
    have bound := cap_odd R s _ sr (twist_global bk tag) ((survives tag).resolve_left miss)
    rw [twisted_mass R s β sr tag] at bound
    linarith only [bound,old_nonneg L s α sl]


include sl sr in
/-- The actual simple cycles assembled across a three-edge cut satisfy
all full-source constraints. The output itself can be used as a child
in a subsequent two-sum or three-edge-cut assembly. -/
theorem physical_three_cut_source [Fintype E] [Fintype A] :
    SourceConditions (ThreeCut.assemble L R) := by
  constructor
  · intro s e
    have unitL p := (port L s p).trans (sl.unit s _)
    have unitR p := (port R s p).trans (sr.unit s _)
    have same : (ThreeCut.assemble L R).load s e=(rows L s).outputLoad (rows R s) e := by
      unfold Payment.load Rows.outputLoad ThreeCut.assemble
      apply sum_congr rfl
      intro i _
      rcases i with i|j|⟨k,i,j⟩ <;> simp only [Rows.edges,rows,Rows.value]
    rw [same]
    rcases e with (a|b)|p
    · exact ((Rows.left_load _ _ unitR a).trans (inner L s a)).trans (sl.unit s _)
    · exact ((Rows.right_load _ _ unitL b).trans (inner R s b)).trans (sr.unit s _)
    · exact Rows.cut_load _ _ unitL unitR p
  · rintro (i|j|⟨k,i,j⟩) s
    · exact sl.bounds _ _
    · exact sr.bounds _ _
    · let x := (L.label i.val s).weight
      let y := (R.label j.val s).weight
      change 0≤2*x*y ∧ 2*x*y≤1/2
      obtain ⟨lx,ux⟩ := sl.bounds i.val s
      obtain ⟨ly,uy⟩ := sr.bounds j.val s
      have a : 0 ≤ x := lx
      have b : 0 ≤ y := ly
      have c : x ≤ 1/2 := ux
      have d : y ≤ 1/2 := uy
      exact ⟨mul_nonneg (mul_nonneg (by norm_num) a) b,by nlinarith only [mul_le_mul c d b (by norm_num)]⟩
  · intro s χ lc nz
    apply (parent_three_odd L R sl sr s χ lc nz).trans_eq
    exact sum_congr rfl (fun i _ => by by_cases q : χ ((ThreeCut.assemble L R).edges i)=0 <;> simp [q])

end
end DistinctCycleLengths.V2.TwoState.Hull
