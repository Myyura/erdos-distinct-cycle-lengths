module
public import DistinctCycleLengths.V2KernelCutSourceReduction
public import DistinctCycleLengths.V2AllBlockPayment

/-! Polygons carry one cycle of weight one in the two-sum induction.
On intermediate blocks carry odd and physical loads without a half cap. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.EarCount Mesh.Subdivision TwoSum RigidApex
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E V F U : Type} {g : E → V × V} {h : F → U × U}

def HasOddReserve [Fintype E] [Fintype V] [DecidableEq E] (g : E → V × V) (b : ℝ) : Prop :=
  ∃ P : Payment g, OddSource P ∧ ∀ s,b≤sourceReserve P s

theorem HasReserve.toOdd [Fintype E] [Fintype V] [DecidableEq E] {b : ℝ} (q : HasReserve g b) :
    HasOddReserve g b := by
  obtain ⟨P,src,pay⟩ := q
  exact ⟨P,src.toOdd,pay⟩

theorem odd_reserve_mono [Fintype E] [Fintype V] [DecidableEq E] {a b : ℝ}
    (le : a≤b) (q : HasOddReserve g b) : HasOddReserve g a := by
  obtain ⟨P,src,pay⟩ := q
  exact ⟨P,src,fun s => le.trans (pay s)⟩

attribute [local instance 3000] Classical.propDecidable in
theorem odd_reserve_transport [Fintype E] [Fintype F] [Fintype V] [Fintype U] [DecidableEq E]
    [DecidableEq F] (L : Relabelling g h) {b : ℝ} (q : HasOddReserve g b) : HasOddReserve h b := by
  obtain ⟨P,src,pay⟩ := q
  refine ⟨L.payment P,⟨?_,src.nonneg,?_⟩,fun s => (pay s).trans_eq (reserve_relabelling L P s).symm⟩
  · intro s f
    obtain ⟨e,rfl⟩ := L.edge.surjective f
    simpa [Payment.load,Relabelling.payment] using src.unit s e
  · intro s χ add nz
    let push (S : Finset E) := S.map L.edge.toEmbedding
    let ψ := χ ∘ push
    have linear : Character g ψ := by
      intro S T es et
      have eq : push (S ∆ T)=push S ∆ push T := by
        ext e; simp only [push,mem_symmDiff,mem_map_equiv]
      simpa only [ψ,Function.comp_apply,eq] using add _ _ ((L.even S).mpr es) ((L.even T).mpr et)
    obtain ⟨T,ev,odd⟩ := nz
    let S := T.map L.edge.symm.toEmbedding
    have eq : push S=T := by ext e;simp [push,S]
    exact src.odd s ψ linear
      ⟨S,(L.even S).mp (by change Circulation h (push S);rwa [eq]),by simpa [ψ,eq] using odd⟩

attribute [local instance 3000] Classical.propDecidable in
theorem odd_reserve_two_sum [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (D : PhysicalSplit g) {a b : ℝ} (left : HasOddReserve D.leftEnds a)
    (right : HasOddReserve D.rightEnds b) : HasOddReserve g (a+b) := by
  obtain ⟨L,ls,lb⟩ := left
  obtain ⟨R,rs,rb⟩ := right
  exact ⟨TwoSum.assemble D L R,physical_two_sum_odd D L R ls rs,fun s =>
    (add_le_add (lb s) (rb s)).trans_eq (physical_two_sum_reserve D L R ls.unit rs.unit s).symm⟩

theorem polygon_odd_reserve [Fintype E] [Fintype V] [DecidableEq E]
    (cycle : Circuit g univ) (order : Fintype.card E=Fintype.card V) : HasOddReserve g 0 := by
  let P : Payment g := ⟨Unit,inferInstance,fun _ => univ,fun _ => cycle,
    fun _ _ _ => Subsingleton.elim ..,fun _ _ => ⟨1,0⟩⟩
  refine ⟨P,⟨fun s e => by simp [P,Payment.load],fun _ _ => zero_le_one,?_⟩,?_⟩
  · intro s χ add nz
    obtain ⟨S,ev,odd⟩ := nz
    rcases cycle.2.2 S (subset_univ _) ev with zero|eq
    · subst S
      have emp : Circulation g ∅ := by intro c;simp [moment]
      have atZero := add ∅ ∅ emp emp
      simp only [symmDiff_self] at atZero
      exact (odd (by simpa using add_left_cancel (show χ ∅+χ ∅=χ ∅+0 by simpa using atZero.symm))).elim
    · subst S
      simp [P,odd]
  · intro s
    simp [P,sourceReserve,sourceScore,scoreBaseline,order,entropyValue,kappa]
    norm_num

theorem three_roads_odd_reserve : HasOddReserve (roads 3) 0 := by
  let P : Payment (roads 3) := {
    I := Fin 3, finite := inferInstance, edges := univ.erase, unique := by
      intro i j eq
      by_contra neq
      exact (notMem_erase i univ) (eq ▸ mem_erase.mpr ⟨neq,mem_univ _⟩)
    valid := fun i => (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp
      (by fin_cases i <;> decide))
    label := fun _ _ => ⟨1/2,0⟩ }
  have cycles : ∀ (S : Finset (Fin 3)), Circulation (roads 3) S →
      S=∅ ∨ S=univ.erase 0 ∨ S=univ.erase 1 ∨ S=univ.erase 2 := by
    intro S e
    have ev := circulation_iff.mp e
    clear e
    unfold EvenEdges at ev
    revert ev S
    decide
  refine ⟨P,⟨?_,fun i s => by change 0≤(1/2:ℝ);norm_num,?_⟩,?_⟩
  · intro s f
    simp only [P,Payment.load,Fin.sum_univ_three]
    fin_cases f <;> norm_num
  · intro s χ add nz
    have p (i : Fin 3) : Circulation (roads 3) (univ.erase i) := (P.valid i).2.1
    have rel := add _ _ (p 0) (p 1)
    have eq : univ.erase (0:Fin 3) ∆ univ.erase 1=univ.erase 2 := by decide
    rw [eq] at rel
    have nonzero : χ (univ.erase 0)≠0 ∨ χ (univ.erase 1)≠0 ∨ χ (univ.erase 2)≠0 := by
      obtain ⟨S,ev,odd⟩ := nz
      rcases cycles S ev with rfl|rfl|rfl|rfl
      · have emp : Circulation (roads 3) ∅ := by intro c;simp [moment]
        have atZero := add ∅ ∅ emp emp
        simp only [symmDiff_self] at atZero
        exact (odd (by simpa using add_left_cancel (show χ ∅+χ ∅=χ ∅+0 by simpa using atZero.symm))).elim
      · exact Or.inl odd
      · exact Or.inr (Or.inl odd)
      · exact Or.inr (Or.inr odd)
    have bool (a b c : ZMod 2) (sum : c=a+b) (nz : a≠0 ∨ b≠0 ∨ c≠0) :
        (if a≠0 then 1 else 0)+(if b≠0 then 1 else 0)+(if c≠0 then 1 else 0)≥(2:ℕ) := by decide +revert
    have atLeast := bool _ _ _ rel nonzero
    simp only [P,Fin.sum_univ_three]
    by_cases a : χ (univ.erase 0)=0 <;> by_cases b : χ (univ.erase 1)=0 <;>
      by_cases c : χ (univ.erase 2)=0 <;> (try norm_num [a,b,c] at atLeast) <;> norm_num [a,b,c]
  · intro s
    have half : entropyValue (1/2)=4/3 := by
      have pos := (Real.log_pos (by norm_num : 1<(2:ℝ))).ne'
      unfold entropyValue
      rw [one_div,Real.log_inv]
      field_simp
      ring
    change 0≤(∑ _ : Fin 3,entropyValue (1/2)) - scoreBaseline (3-2+1)
    norm_num [scoreBaseline,half]

end
end DistinctCycleLengths.V2.TwoState.Hull
