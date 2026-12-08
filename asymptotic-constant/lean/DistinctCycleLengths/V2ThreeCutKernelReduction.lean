module
public import DistinctCycleLengths.V2ThreeCutCoverage
public import DistinctCycleLengths.V2ThreeCutConnectivity
public import DistinctCycleLengths.V2PaymentTransport

/-! Every 3-connected simple graph inherits the payments of 3-connected
simple kernels with no nontrivial three-edge cut. -/
@[expose] public section
namespace DistinctCycleLengths.V2.ThreeCut
open Finset SimpleGraph RigidApex TwoTrees Mesh.Subdivision TwoState
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (S : Finset V)
theorem ends_adj {W : Type} (Y : SimpleGraph W) (e : Y.edgeSet) :
    Y.Adj (ends Y e).1 (ends Y e).2 :=
  Y.mem_edgeSet.mp (by rw [show s((ends Y e).1,(ends Y e).2)=e.val from e.val.out_eq];exact e.property)

def capTag (u : Fin 3 → ↥S) (port : ∀ i, portVertex G S (u i)) :
    (sideGraph G S).edgeSet ⊕ Fin 3 → (capped G S).edgeSet
  | .inl e => ⟨s(some (ends (sideGraph G S) e).1,some (ends (sideGraph G S) e).2),ends_adj _ e⟩
  | .inr i => ⟨s(some (u i),none),port i⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cap_relabelling (u : Fin 3 → ↥S) (inj : Function.Injective u)
    (cover : ∀ z, portVertex G S z ↔ ∃ i, u i=z) :
    Nonempty (Relabelling (cap (ends (sideGraph G S)) u) (ends (capped G S))) := by
  let port i := (cover _).mpr ⟨i,rfl⟩
  let tag := capTag G S u port
  have one : Function.Injective tag := by
    rintro (a|a) (b|b) eq
    all_goals have h := congrArg Subtype.val eq
    · have e := congrArg (Sym2.map (Option.elim' (ends _ a).1 id)) h
      change Sym2.map _ s(some (ends _ a).1,some (ends _ a).2) =
        Sym2.map _ s(some (ends _ b).1,some (ends _ b).2) at e
      simp only [Sym2.map_mk,Option.elim'_some] at e
      exact congrArg Sum.inl (Subtype.ext (a.val.out_eq.symm.trans (e.trans b.val.out_eq)))
    · change s(some _,some _)=s(some _,none) at h
      rcases Sym2.eq_iff.mp h with ⟨_,z⟩|⟨z,_⟩ <;> contradiction
    · change s(some _,none)=s(some _,some _) at h
      rcases Sym2.eq_iff.mp h with ⟨_,z⟩|⟨_,z⟩ <;> contradiction
    · change s(some (u a),none)=s(some (u b),none) at h
      rcases Sym2.eq_iff.mp h with ⟨z,_⟩|⟨z,_⟩
      · exact congrArg Sum.inr (inj (Option.some.inj z))
      · contradiction
  have onto : Function.Surjective tag := by
    rintro ⟨z,hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      cases a with
      | none =>
        cases b with
        | none => exact False.elim hz
        | some b =>
          obtain ⟨i,hi⟩ := (cover b).mp hz
          exact ⟨.inr i,Subtype.ext (by change s(some (u i),none)=_;rw [hi,Sym2.eq_swap])⟩
      | some a =>
        cases b with
        | none =>
          obtain ⟨i,hi⟩ := (cover a).mp hz
          exact ⟨.inr i,Subtype.ext (by change s(some (u i),none)=_;rw [hi])⟩
        | some b =>
          let f : (sideGraph G S).edgeSet := ⟨s(a,b),hz⟩
          exact ⟨.inl f,Subtype.ext (congrArg (Sym2.map some) f.val.out_eq)⟩
  let perm := Equiv.ofBijective tag ⟨one,onto⟩
  exact ⟨⟨perm,Equiv.refl _,by
    rintro (e|i)
    · exact Sym2.mk_eq_mk_iff.mp (perm (.inl e)).val.out_eq.symm
    · exact Sym2.mk_eq_mk_iff.mp (perm (.inr i)).val.out_eq.symm⟩⟩

def NoThreeCut := ∀ S : Finset V, 2≤S.card → 2≤Sᶜ.card → (crossEdges G S Sᶜ).card≠3

/-- The three actual crossing edges identify the two capped shore
presentations and the joined presentation with their original simple graphs. -/
theorem cut_presentations (rigid : VertexConnectivity G 3) (inside : 2≤S.card)
    (outside : 2≤Sᶜ.card) (three : (crossEdges G S Sᶜ).card=3) :
    ∃ (u : Fin 3 → ↥S) (v : Fin 3 → ↥(Sᶜ)),
      Nonempty (Relabelling (cap (ends (sideGraph G S)) u) (ends (capped G S))) ∧
      Nonempty (Relabelling (cap (ends (sideGraph G Sᶜ)) v) (ends (capped G Sᶜ))) ∧
      Nonempty (Relabelling (joined (ends (sideGraph G S)) (ends (sideGraph G Sᶜ)) u v) (ends G)) := by
  let sel := (Fintype.equivFinOfCardEq (show Fintype.card ↥(crossEdges G S Sᶜ)=3 by
    simpa only [Fintype.card_coe] using three)).symm
  let u (i : Fin 3) := inShore G S (sel i)
  let v (i : Fin 3) := outShore G S (sel i)
  have injL : Function.Injective u := (ports_injective G S rigid inside outside three).comp sel.injective
  have rev : (crossEdges G Sᶜ Sᶜᶜ).card=3 := by simpa using (cross_card G S).trans three
  let flip (t : ↥(crossEdges G S Sᶜ)) : ↥(crossEdges G Sᶜ Sᶜᶜ) :=
    ⟨t.val.swap,(cross_mem G).mpr ⟨((cross_mem G).mp t.property).2.1,
      by simpa using ((cross_mem G).mp t.property).1,((cross_mem G).mp t.property).2.2.symm⟩⟩
  have injR : Function.Injective v := by
    intro i j eq
    have h := ports_injective G Sᶜ rigid outside (by simpa using inside) rev
      (a₁ := flip (sel i)) (a₂ := flip (sel j)) (Subtype.ext (congrArg Subtype.val eq))
    exact sel.injective (Subtype.ext (congrArg Prod.swap (congrArg Subtype.val h)))
  have ontoL (z : ↥S) : portVertex G S z ↔ ∃ i, u i=z := by
    constructor
    · rintro ⟨y,hy,adj⟩
      let e : ↥(crossEdges G S Sᶜ) := ⟨(z.val,y),(cross_mem G).mpr ⟨z.property,mem_compl.mpr hy,adj⟩⟩
      exact ⟨sel.symm e,Subtype.ext (by simp [u,e])⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,mem_compl.mp ((cross_mem G).mp (sel i).property).2.1,((cross_mem G).mp (sel i).property).2.2⟩
  have ontoR (z : ↥(Sᶜ)) : portVertex G Sᶜ z ↔ ∃ i, v i=z := by
    constructor
    · rintro ⟨y,hy,adj⟩
      let e : ↥(crossEdges G S Sᶜ) := ⟨(y,z.val),(cross_mem G).mpr ⟨by simpa using hy,z.property,adj.symm⟩⟩
      exact ⟨sel.symm e,Subtype.ext (by simp [v,e])⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,fun hy => mem_compl.mp hy ((cross_mem G).mp (sel i).property).1,
        ((cross_mem G).mp (sel i).property).2.2.symm⟩
  obtain ⟨l⟩ := cap_relabelling G S u injL ontoL
  obtain ⟨r⟩ := cap_relabelling G Sᶜ v injR ontoR
  let edge := ((Equiv.refl _).sumCongr sel).trans (cutEquiv G S)
  let vert : (↥S ⊕ ↥(Sᶜ)) ≃ V := Equiv.ofBijective (shoreVertex S) ⟨(shoreVertex S).injective,by
    intro x;by_cases hx : x∈S
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr ⟨x,mem_compl.mpr hx⟩,rfl⟩⟩
  let iso : Relabelling (joined (ends (sideGraph G S)) (ends (sideGraph G Sᶜ)) u v) (ends G) :=
    ⟨edge,vert,by
      intro z
      apply Sym2.mk_eq_mk_iff.mp
      apply Eq.trans _ (edge z).val.out_eq.symm
      rcases z with (e|e)|i
      · exact congrArg (Sym2.map (Subtype.val : ↥S → V)) e.val.out_eq
      · exact congrArg (Sym2.map (Subtype.val : ↥(Sᶜ) → V)) e.val.out_eq
      · rfl⟩
  exact ⟨u,v,⟨l⟩,⟨r⟩,⟨iso⟩⟩

/-- A cut lists the actual crossing edges of the original simple graph,
with their physical endpoints, each exactly once. -/
theorem simple_step (μ : Fin 2 → ℝ) (prob : ∑ s, μ s=1)
    (A : (Fin 2 → Label) → Prop)
    (stable : ∀ x y, A x → A y → A (fun s => join 2 (16/3) (x s) (y s)))
    (rigid : VertexConnectivity G 3) (inside : 2≤S.card)
    (outside : 2≤Sᶜ.card) (three : (crossEdges G S Sᶜ).card=3)
    (left : Coverage (ends (capped G S)) μ A)
    (right : Coverage (ends (capped G Sᶜ)) μ A) : Coverage (ends G) μ A := by
  obtain ⟨_,_,⟨l⟩,⟨r⟩,⟨iso⟩⟩ := cut_presentations G S rigid inside outside three
  exact iso.coverage (coverage μ prob A stable (l.symm.coverage left) (r.symm.coverage right))

/-- Induction is strictly on the number of vertices. The only leaf hypothesis
concerns actual simple 3-connected graphs without a nontrivial 3-edge cut. -/
theorem kernel_reduction (μ : Fin 2 → ℝ) (prob : ∑ s, μ s=1)
    (A : (Fin 2 → Label) → Prop)
    (stable : ∀ x y, A x → A y → A (fun s => join 2 (16/3) (x s) (y s)))
    (core : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      VertexConnectivity H 3 → NoThreeCut H → Coverage (ends H) μ A)
    (rigid : VertexConnectivity G 3) : Coverage (ends G) μ A := by
  suffices all : ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W=n → VertexConnectivity H 3 → Coverage (ends H) μ A by
    exact all _ G rfl rigid
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ H _ count conn
    by_cases no : NoThreeCut H
    · exact core H conn no
    · unfold NoThreeCut at no
      push Not at no
      obtain ⟨T,inside,outside,three⟩ := no
      have reverse : (crossEdges H Tᶜ Tᶜᶜ).card=3 := by simpa using (cross_card H T).trans three
      apply simple_step H T μ prob A stable conn inside outside three
      · exact ih _ (count ▸ capped_smaller T outside) _ rfl (capped_rigid H T conn inside outside three.le)
      · exact ih _ (count ▸ capped_smaller Tᶜ (by simpa using inside)) _ rfl
          (capped_rigid H Tᶜ conn outside (by simpa using inside) reverse.le)

end
end DistinctCycleLengths.V2.ThreeCut
