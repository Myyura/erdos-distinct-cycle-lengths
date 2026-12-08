module
public import DistinctCycleLengths.V2KernelDenseStrong

/-! A proper three-edge sum adds the density defects as well as
the source reserves. One strong constituent absorbs a zero-reserve
constituent. These identities control composite deletion children. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh.EarCount SimpleGraph RigidApex ThreeCut
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E V F U : Type} {g : E → V × V} {h : F → U × U}

def densityDefect [Fintype E] [Fintype V] (_g : E → V × V) : ℤ :=
  3*((Fintype.card V:ℤ)-1)-(Fintype.card E:ℤ)

theorem defect_relabelling [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (L : Relabelling g h) : densityDefect g=densityDefect h := by
  simp only [densityDefect,←Fintype.card_congr L.edge,←Fintype.card_congr L.vert]

theorem credit_antitone [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (le : excessRank g≤excessRank h) : strongCredit h ≤ strongCredit g := by
  have eqn {A B : Type} [Fintype A] [Fintype B] (j : A → B × B) :
      strongCredit j = (2*(3398/1557)-4) - (1343/3114000)*(excessRank j : ℝ) := by
    simp only [strongCredit,scoreBaseline,excessRank,Int.cast_sub,Int.cast_natCast,Int.cast_one]
    ring
  rw [eqn,eqn]
  gcongr

theorem hasReserve_mono [Fintype E] [Fintype V] [DecidableEq E] {a b : ℝ}
    (le : a≤b) (src : HasReserve g b) : HasReserve g a := by
  obtain ⟨P,src,pay⟩ := src
  exact ⟨P,src,fun s => le.trans (pay s)⟩

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W)

theorem simple_cut_defect (rigid : VertexConnectivity G 3) (inside : 2≤S.card)
    (outside : 2≤Sᶜ.card) (three : (crossEdges G S Sᶜ).card=3) :
    densityDefect (ends (capped G S))+densityDefect (ends (capped G Sᶜ))=densityDefect (ends G) := by
  obtain ⟨u,v,⟨l⟩,⟨r⟩,⟨iso⟩⟩ := cut_presentations G S rigid inside outside three
  rw [←defect_relabelling l,←defect_relabelling r,←defect_relabelling iso]
  simp only [densityDefect,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

theorem rigid_excess (conn : VertexConnectivity G 3) : excessRank (ends G)=(sizeRank G:ℤ)-2 := by
  have eq := rank_eq_cast G conn
  unfold excessRank RigidApex.rank at *
  rw [G.edgeFinset_card] at eq
  omega

theorem rigid_excess_nonneg (conn : VertexConnectivity G 3) : 0≤excessRank (ends G) := by
  rw [rigid_excess G conn]
  have bounds := max_degree_data G conn
  omega

def StrongOrBaseline [Fintype E] [Fintype V] [DecidableEq E] (g : E → V × V) : Prop :=
  HasReserve g (strongCredit g) ∨ (2≤densityDefect g ∧ HasReserve g 0)

/-- Decompose at all proper three-edge cuts. A surviving deficit
requires every leaf to have positive density defect, hence a density defect of at least two. -/
theorem three_cut_constituents (bound : ℕ)
    (core : ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj],
      VertexConnectivity H 3 → NoThreeCut H → sizeRank H ≤ bound → StrongOrBaseline (ends H))
    (conn : VertexConnectivity G 3) (rankBound : sizeRank G ≤ bound) : StrongOrBaseline (ends G) := by
  suffices all : ∀ n : ℕ, ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X)
      [DecidableRel H.Adj], Fintype.card X=n → VertexConnectivity H 3 → sizeRank H≤bound →
      StrongOrBaseline (ends H) by
    exact all _ G rfl conn rankBound
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ H _ count rigid limit
    by_cases no : NoThreeCut H
    · exact core H rigid no limit
    · unfold NoThreeCut at no
      push Not at no
      obtain ⟨T,inside,outside,three⟩ := no
      have reverse : (crossEdges H Tᶜ Tᶜᶜ).card=3 := by simpa using (cross_card H T).trans three
      have lc := capped_rigid H T rigid inside outside three.le
      have rc := capped_rigid H Tᶜ rigid outside (by simpa using inside) reverse.le
      have ex := simple_cut_excess H T rigid inside outside three
      have ln := rigid_excess_nonneg _ lc
      have rn := rigid_excess_nonneg _ rc
      have ll : excessRank (ends (capped H T))≤excessRank (ends H) := by omega
      have rr : excessRank (ends (capped H Tᶜ))≤excessRank (ends H) := by omega
      have lrank := ll
      have rrank := rr
      rw [rigid_excess _ lc,rigid_excess _ rigid] at lrank
      rw [rigid_excess _ rc,rigid_excess _ rigid] at rrank
      have left := ih _ (count ▸ capped_smaller T outside) _ rfl lc (by omega)
      have right := ih _ (count ▸ capped_smaller Tᶜ (by simpa using inside)) _ rfl rc (by omega)
      rcases left with a|⟨la,a⟩ <;> rcases right with b|⟨lb,b⟩
      · exact Or.inl (simple_cut_strong H T rigid inside outside three a b)
      · exact Or.inl (hasReserve_mono (by simpa using credit_antitone ll)
          (simple_cut_hasReserve H T rigid inside outside three a b))
      · exact Or.inl (hasReserve_mono (by simpa using credit_antitone rr)
          (simple_cut_hasReserve H T rigid inside outside three a b))
      · have debt := simple_cut_defect H T rigid inside outside three
        exact Or.inr ⟨by omega,by simpa using simple_cut_hasReserve H T rigid inside outside three a b⟩

end
end DistinctCycleLengths.V2.TwoState.Hull
