module
public import DistinctCycleLengths.V2ParallelPayment
public import DistinctCycleLengths.V2SimplePayment
public import DistinctCycleLengths.V2TwoStateReduction

/-! Irreducible simple kernels suffice for all cyclic blocks, including
loops and parallel roads. Nested induction on vertex and edge count
keeps the virtual edges in the decomposition. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset SimpleGraph RigidApex TwoTrees Structure Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem simple_two_bound {E V : Type} [Fintype E] [Fintype V] (g : E → V × V)
    (two : Fintype.card V=2) (nl : ∀ e,(g e).1≠(g e).2) (unique : Function.Injective (edgeTag g)) :
    Fintype.card E≤1 := by
  let v := Fintype.equivFinOfCardEq two
  have pair : ∀ a b : Fin 2,a≠b → s(a,b)=s(0,1) := by decide
  have shape (e : E) : edgeTag g e=Sym2.map v.symm s(0,1) := by
    rw [←pair _ _ (v.injective.ne (nl e))]
    simp [edgeTag]
  have ss : Subsingleton E := ⟨fun a b => unique ((shape a).trans (shape b).symm)⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr ss

abbrev KernelInput (μ : Fin 2 → ℝ) (A : (Fin 2 → Label) → Prop) :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    VertexConnectivity H 3 → ThreeCut.NoThreeCut H → Coverage (ends H) μ A

variable (μ : Fin 2 → ℝ) (prob : ∑ s,μ s=1) (A : (Fin 2 → Label) → Prop)
variable (A₀ : (Fin 2 → Label) → Prop) (embed : ∀ a,A₀ a → A a)
variable (single : A singleLabel) (theta : A thetaLabel)
variable (two : ∀ x y, A x → A y → A (fun s => join 1 2 (x s) (y s)))
variable (three : ∀ x y, A₀ x → A₀ y → A₀ (fun s => join 2 (16/3) (x s) (y s)))
variable (core : KernelInput μ A₀)

include prob embed single theta two three core in
theorem biconnected_payment {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (nl : ∀ e,(g e).1≠(g e).2) (conn : BiconnectedOn g univ univ)
    (eligible : (Fintype.card V=2 ∧ 2≤Fintype.card E) ∨ 3≤Fintype.card V) : Coverage g μ A := by
  let P (n m : ℕ) := ∀ {B Z : Type} [Fintype B] [Fintype Z] [DecidableEq B] [DecidableEq Z]
    (h : B → Z × Z), Fintype.card Z=n → Fintype.card B=m → (∀ e,(h e).1≠(h e).2) →
    BiconnectedOn h univ univ → (n=2 ∧ 2≤m) ∨ 3≤n → Coverage h μ A
  suffices rec : ∀ n m, P n m by exact rec _ _ g rfl rfl nl conn eligible
  intro n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m fewer =>
      intro B Z _ _ _ _ h nv ne noloop hconn good
      by_cases base : n=2 ∧ m=2
      · obtain ⟨L⟩ := roads_relabelling h 2 (ne.trans base.2) (nv.trans base.1) noloop
        exact L.symm.coverage (two_roads μ prob single)
      by_cases distinct : Function.Injective (edgeTag h)
      · have minV : 3≤n := by
          rcases good with ⟨low,enough⟩|large
          · have le := simple_two_bound h (nv.trans low) noloop distinct
            omega
          · exact large
        by_cases large : 3 < Fintype.card Z
        · rcases split_or_rigid hconn large with cut|rigid
          · obtain ⟨T⟩ := cut
            let D := PhysicalSplit.ofTwoSplit T
            have counts := card_union_add_card_inter T.left.verts T.right.verts
            rw [T.cover,T.shared,card_pair T.distinct,card_univ] at counts
            have l : Fintype.card ↥T.left.verts<n := by simpa only [Fintype.card_coe,←nv] using T.leftSmall
            have r : Fintype.card ↥T.right.verts<n := by simpa only [Fintype.card_coe,←nv] using T.rightSmall
            have lg : 3≤Fintype.card ↥T.left.verts := by simp only [Fintype.card_coe] at l r ⊢; omega
            have rg : 3≤Fintype.card ↥T.right.verts := by simp only [Fintype.card_coe] at l r ⊢; omega
            apply TwoSum.coverage D μ prob A two
            · exact smaller _ l _ D.leftEnds rfl rfl (D.left_loopless noloop) (D.children hconn).1 (Or.inr lg)
            · exact smaller _ r _ D.rightEnds rfl rfl (D.right_loopless noloop) (D.children hconn).2 (Or.inr rg)
          · obtain ⟨L⟩ := simple_relabelling noloop distinct
            obtain ⟨D,unit,ok,pay⟩ := L.symm.coverage (ThreeCut.kernel_reduction (underlying h) μ prob A₀ three core rigid)
            exact ⟨D,unit,fun i => embed _ (ok i),pay⟩
        · have card : Fintype.card Z=3 := by omega
          exact complete_three h card noloop distinct (small_complete hconn card.le) μ prob single
      · unfold Function.Injective at distinct
        push Not at distinct
        obtain ⟨a,b,equal,diff⟩ := distinct
        have same : SameEnds (h b) (h a) := Sym2.mk_eq_mk_iff.mp equal.symm
        let D := PhysicalSplit.parallel a b diff (noloop a) same
        obtain ⟨verts,edges,twoVerts,threeEdges⟩ := PhysicalSplit.parallel_sizes a b diff (noloop a) same
        have lower : Fintype.card (Option ↥D.left.edges)<m := by change _+1=_ at edges; dsimp [D]; omega
        have ok : (n=2 ∧ 2≤Fintype.card (Option ↥D.left.edges)) ∨ 3≤n := by
          rcases good with ⟨h2,hm⟩|hv
          · left; refine ⟨h2,?_⟩; dsimp [D]; omega
          · exact Or.inr hv
        apply TwoSum.coverage D μ prob A two
        · exact fewer _ lower D.leftEnds (verts.trans nv) rfl (D.left_loopless noloop) (D.children hconn).1 ok
        · obtain ⟨L⟩ := roads_relabelling D.rightEnds 3 threeEdges twoVerts (D.right_loopless noloop)
          exact L.symm.coverage (three_roads μ prob theta)

include prob embed single theta two three core in
theorem cyclic_block_payment {m n : ℕ} (G : Edges m n) (hg : isCyclicBlock G=true) : Coverage G μ A := by
  have full := block_connected hg
  simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hg
  rcases hg with ⟨rfl,rfl⟩|⟨nl,bundle|large⟩
  · exact singleton_loop G μ prob single
  · obtain ⟨rfl,edges⟩ := bundle
    apply biconnected_payment μ prob A A₀ embed single theta two three core G nl _ (Or.inl ⟨by simp,by simpa using edges⟩)
    intro blocked
    cases blocked with
    | none => simpa [alive] using full
    | some v =>
      have uniq (a b : Fin 2) (ha : a≠v) (hb : b≠v) : a=b := by
        fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all
      have survivor : ∃ w : Fin 2,w≠v := by fin_cases v; exact ⟨1,by decide⟩; exact ⟨0,by decide⟩
      obtain ⟨w,hw⟩ := survivor
      refine ⟨⟨w,mem_univ _,by simpa [alive] using hw⟩,?_⟩
      intro c _ a ha b hb
      exact congrArg c (uniq a b (by simpa [alive] using ha.2) (by simpa [alive] using hb.2))
  · obtain ⟨⟨size,_⟩,deleted⟩ := large
    apply biconnected_payment μ prob A A₀ embed single theta two three core G nl _ (Or.inr (by simpa using size))
    intro blocked
    cases blocked with
    | none => simpa [alive] using full
    | some v => simpa [alive] using (cut_iff_vertex G _).mp (deleted v)

include prob embed single theta two three core in
/-- The full graph assembly from irreducible simple kernels to the positive
edge-length price inequality on every connected labelled multigraph. -/
theorem price_of_kernel_input (p : ℝ → ℝ) (meas : Measurable p) (pos : ∀ t,0≤p t)
    (integ : MeasureTheory.IntegrableOn p (Set.Ioi 0))
    (line : ∀ a, A a → ∀ t : ℝ, 0<t → (∑ s, μ s*((a s).height-(a s).weight*t)) ≤ p t) :
    IsCyclePrice p :=
  price_of_block_coverage μ prob A p meas pos integ line (cyclic_block_payment μ prob A A₀ embed single theta two three core)

end
end DistinctCycleLengths.V2.TwoState
