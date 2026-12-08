module
public import DistinctCycleLengths.V2KernelCharacterExtension
public import DistinctCycleLengths.V2KernelSumReserve

/-! Gluing full physical character loads across an actual two-vertex
separation. A twist at the virtual edge accounts for the opposite
shore's parity. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh.EarCount TwoSum TwoSum.PartRows
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 3000] Classical.propDecidable

structure SourceConditions {E V : Type} [DecidableEq E] {g : E → V × V} (P : Payment g) : Prop where
  unit : P.UnitLoads
  bounds : ∀ i s,0 ≤ (P.label i s).weight ∧ (P.label i s).weight ≤ 1/2
  odd : ∀ s χ,Character g χ → NontrivialCharacter g χ →
    1 ≤ ∑ i,if χ (P.edges i)≠0 then (P.label i s).weight else 0

/-- On intermediate two-sum pieces, including a single polygon, the odd
loads and nonnegativity make sense before imposing the half cap. -/
structure OddSource {E V : Type} [DecidableEq E] {g : E → V × V} (P : Payment g) : Prop where
  unit : P.UnitLoads
  nonneg : ∀ i s,0 ≤ (P.label i s).weight
  odd : ∀ s χ,Character g χ → NontrivialCharacter g χ →
    1 ≤ ∑ i,if χ (P.edges i)≠0 then (P.label i s).weight else 0

theorem SourceConditions.toOdd {E V : Type} [DecidableEq E] {g : E → V × V} {P : Payment g}
    (h : SourceConditions P) : OddSource P := ⟨h.unit,fun i s => (h.bounds i s).1,h.odd⟩

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {G : E → V × V} (D : PhysicalSplit G) (L : Payment D.leftEnds) (R : Payment D.rightEnds)

private def shore {A : Finset E} (ψ : Finset E → ZMod 2) (p : ZMod 2)
    (S : Finset (Option ↥A)) : ZMod 2 :=
  ψ (phys (eraseNone S)) + if none∈S then p else 0

omit [Fintype E] in
private theorem shore_global {A : Finset E} {ψ : Finset E → ZMod 2} (add : GlobalCharacter ψ)
    (p : ZMod 2) : GlobalCharacter (shore (A:=A) ψ p) := by
  intro S T
  have erase : eraseNone (S ∆ T)=eraseNone S ∆ eraseNone T := by ext e; simp [mem_symmDiff]
  have eq : phys (eraseNone (S ∆ T)) = phys (eraseNone S) ∆ phys (eraseNone T) := by
    rw [erase]
    simp only [phys,Finset.symmDiff_def,map_union,map_sdiff]
  simp only [shore,eq,add _ _]
  by_cases a : none∈S <;> by_cases b : none∈T <;> simp [a,b,mem_symmDiff] <;> abel_nf
  simp [show (2:ZMod 2)=0 from ZMod.natCast_self 2]

private theorem splice_parity {ψ : Finset E → ZMod 2} (global : GlobalCharacter ψ)
    (l : Finset ↥D.left.edges) (r : Finset ↥D.right.edges) :
    ψ (splice D l r)=ψ (phys l)+ψ (phys r) := by
  have xd : phys l ∆ phys r = splice D l r := by
    ext e
    have no : e∈phys l → e∉phys r := by
      intro hl hr
      obtain ⟨i,_,rfl⟩ := mem_map.mp hl
      obtain ⟨j,_,same⟩ := mem_map.mp hr
      change j.val = i.val at same
      exact disjoint_left.mp D.disjoint i.property (same ▸ j.property)
    simp only [mem_symmDiff,splice,mem_union]
    tauto
  rw [←xd,global]

omit [Fintype E] [DecidableEq E] in
private theorem shore_marked {A : Finset E} (ψ : Finset E → ZMod 2) (v : ZMod 2)
    (b : Bool) (r : Finset ↥A) :
    shore ψ v (marked b r)=ψ (phys r)+(if b then v else 0) := by
  cases b <;> simp [shore,marked]

/-- Group the parent character mass on actual output cycles into the
two internal sums and the product of the virtual-edge classes. -/
private theorem split_mass (s : Fin 2) {ψ : Finset E → ZMod 2} (ag : GlobalCharacter ψ) :
    (∑ i : (TwoSum.assemble D L R).I, if ψ ((TwoSum.assemble D L R).edges i)≠0
      then ((TwoSum.assemble D L R).label i s).weight else 0) =
    (∑ i : Old L, if ψ (phys (realEdges L i))≠0 then (L.label i.val s).weight else 0) +
    (∑ j : Old R, if ψ (phys (realEdges R j))≠0 then (R.label j.val s).weight else 0) +
    ∑ i : Mark L, ∑ j : Mark R,
      if ψ (phys (realEdges L i))+ψ (phys (realEdges R j))≠0
      then (L.label i.val s).weight*(R.label j.val s).weight else 0 := by
  change (∑ i : Index D L R,if ψ (outputEdges D L R i)≠0 then (outputLabel D L R i s).weight else 0)=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [outputEdges,outputLabel,splice_parity D ag,phys,map_empty,global_zero ag,zero_add,add_zero,
    join,one_mul,add_assoc,PhysicalSplit.flip]

/-- A child full-load inequality, written in the old and marked classes
for the additive twist of its character at the virtual edge. -/
private theorem child_odd {A B : Type} {Z : Finset A} [DecidableEq A]
    {g : Option ↥Z → B × B} (P : Payment g) (src : OddSource P)
    (s : Fin 2) {ψ : Finset A → ZMod 2} (ag : GlobalCharacter ψ) (p : ZMod 2)
    (nz : NontrivialCharacter g (shore ψ p)) :
    1 ≤ (∑ i : Old P, if ψ (phys (realEdges P i))≠0 then (P.label i.val s).weight else 0) +
      ∑ i : Mark P, if ψ (phys (realEdges P i))+p≠0 then (P.label i.val s).weight else 0 := by
  have hc := src.odd s _ (fun S T _ _ => shore_global ag p S T) nz
  rw [←part_sum P] at hc
  have old (i : Old P) : shore ψ p (P.edges i.val)=ψ (phys (realEdges P i)) := by simp [shore,realEdges,i.property]
  have mark (i : Mark P) : shore ψ p (P.edges i.val)=ψ (phys (realEdges P i))+p := by simp [shore,realEdges,i.property]
  simpa only [old,mark] using hc


private theorem joined_odd (srcL : OddSource L) (srcR : OddSource R)
    (s : Fin 2) (χ : Finset E → ZMod 2) (lc : Character G χ) (nz : NontrivialCharacter G χ) :
    1 ≤ ∑ i : (TwoSum.assemble D L R).I, if χ ((TwoSum.assemble D L R).edges i)≠0
      then ((TwoSum.assemble D L R).label i s).weight else 0 := by
  obtain ⟨ψ,ag,agrees⟩ := extend_character G lc
  let P := TwoSum.assemble D L R
  have agreeRows (i : P.I) : χ (P.edges i)=ψ (P.edges i) := (agrees _ (P.valid i).2.1).symm
  change 1 ≤ ∑ i : P.I,if χ (P.edges i)≠0 then (P.label i s).weight else 0
  simp_rw [agreeRows]
  rw [split_mass D L R s ag]
  let x (i : L.I) := (L.label i s).weight
  let y (j : R.I) := (R.label j s).weight
  let a (i : L.I) := ψ (phys (realEdges L i))
  let b (j : R.I) := ψ (phys (realEdges R j))
  let u := (∑ i : Old L, if a i≠0 then x i else 0)
  let v := (∑ j : Old R, if b j≠0 then y j else 0)
  let z := fun i : Mark L => fun j : Mark R =>
    if a i+b j≠0 then x i*y j else 0
  change 1 ≤ u+v+∑ i,∑ j,z i j
  have xu : (∑ i : Mark L,x i)=1 := (virtual_weight L s).trans (srcL.unit s none)
  have yu : (∑ j : Mark R,y j)=1 := (virtual_weight R s).trans (srcR.unit s none)
  have x0 := fun i => srcL.nonneg i s
  have y0 := fun j => srcR.nonneg j s
  have un : 0≤u := sum_nonneg fun i _ => by split <;> first | exact x0 _ | rfl
  have vn : 0≤v := sum_nonneg fun j _ => by split <;> first | exact y0 _ | rfl
  by_cases all : ∀ p : ZMod 2, NontrivialCharacter D.leftEnds (shore ψ p)
  · have each (j : Mark R) :
        y j ≤ u*y j + ∑ i : Mark L,z i j := by
      have H := child_odd L srcL s ag (b j) (all _)
      have weighted := mul_le_mul_of_nonneg_right H (y0 j)
      rw [one_mul,add_mul] at weighted
      simpa only [u,z,x,a,y,sum_mul,ite_mul,zero_mul] using weighted
    have total := sum_le_sum (s:=univ) (fun j _ => each j)
    rw [yu,sum_add_distrib,←mul_sum,yu,mul_one,sum_comm] at total
    linarith only [total,vn]
  · push Not at all
    obtain ⟨p,vanish⟩ := all
    have zero (S) (ev : Circulation D.leftEnds S) : shore ψ p S=0 := by
      by_contra ne
      exact vanish ⟨S,ev,ne⟩
    have ae (i : Mark L) : a i=p := by
      have eq := zero _ (L.valid i).2.1
      change ψ (phys (realEdges L i))=p
      simp only [shore,ite_eq_left i.property] at eq
      exact add_right_cancel (eq.trans (ZModModule.add_self p).symm)
    have nr : NontrivialCharacter D.rightEnds (shore ψ p) := by
      obtain ⟨T,et,odd⟩ := nz
      obtain ⟨l,r,rfl⟩ := split_set D T
      obtain ⟨flag,left,right⟩ := (splice_circulation D l r).mp et
      have zl := zero _ left
      rw [shore_marked] at zl
      refine ⟨_,right,?_⟩
      intro zr
      rw [shore_marked] at zr
      have pred := (agrees _ et).symm.trans (splice_parity D ag l r)
      apply odd
      rw [pred]
      let b' : ZMod 2 := if flag then p else 0
      have zb := ZModModule.add_self b'
      have le : ψ (phys l) = b' := add_right_cancel (zl.trans zb.symm)
      have re : ψ (phys r) = b' := add_right_cancel (zr.trans zb.symm)
      rw [le,re,zb]
    have qb := child_odd R srcR s ag p nr
    have col (j : Mark R) : (∑ i : Mark L,z i j) =
        if b j + p ≠ 0 then y j else 0 := by
      by_cases good : b j+p≠0
      · have plus : p+b j≠0 := by rwa [add_comm]
        simp only [z,ae,ite_eq_left good,ite_eq_left plus,←sum_mul,xu,one_mul]
      · have plus : ¬p+b j≠0 := by rwa [add_comm]
        simp [z,ae,good,plus]
    rw [sum_comm]
    simp_rw [col]
    change 1≤ v+∑ j : Mark R,if b j+p≠0 then y j else 0 at qb
    linarith only [qb,un]

theorem physical_two_sum_odd (srcL : OddSource L) (srcR : OddSource R) :
    OddSource (TwoSum.assemble D L R) := by
  constructor
  · intro s e
    have cover : e∈D.left.edges ∪ D.right.edges := D.edgeCover ▸ mem_univ _
    rcases mem_union.mp cover with le|ri
    · exact (left_load D L R srcR.unit s ⟨e,le⟩).trans (srcL.unit s _)
    · exact (right_load D L R srcL.unit s ⟨e,ri⟩).trans (srcR.unit s _)
  · rintro (i|j|⟨i,j⟩) s
    · exact srcL.nonneg _ _
    · exact srcR.nonneg _ _
    · change 0 ≤ 1*(L.label i.val s).weight*(R.label j.val s).weight
      rw [one_mul]
      exact mul_nonneg (srcL.nonneg _ _) (srcR.nonneg _ _)
  · exact joined_odd D L R srcL srcR

theorem physical_two_sum_source (srcL : SourceConditions L) (srcR : SourceConditions R) :
    SourceConditions (TwoSum.assemble D L R) := by
  have feasible := physical_two_sum_odd D L R srcL.toOdd srcR.toOdd
  constructor
  · exact feasible.unit
  · rintro (i|j|⟨i,j⟩) s
    · exact srcL.bounds _ _
    · exact srcR.bounds _ _
    · change 0 ≤ 1*(L.label i.val s).weight*(R.label j.val s).weight ∧ 1*(L.label i.val s).weight*(R.label j.val s).weight ≤ 1/2
      obtain ⟨x0,xh⟩ := srcL.bounds i s
      obtain ⟨y0,yh⟩ := srcR.bounds j s
      rw [one_mul]
      exact ⟨mul_nonneg x0 y0, (mul_le_mul_of_nonneg_left (yh.trans (by norm_num : (1:ℝ)/2≤1)) x0).trans
        (by simpa using xh)⟩
  · exact feasible.odd

end
end DistinctCycleLengths.V2.TwoState.Hull
