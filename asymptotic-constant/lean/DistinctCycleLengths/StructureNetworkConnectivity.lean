module
public import DistinctCycleLengths.StructureNetworkComposition
public import DistinctCycleLengths.NetworkTerminalRank

/-! Two-vertex-connectivity is preserved by substituting connected
networks whose two-terminal closures are biconnected. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open RigidApex Mesh.Subdivision TwoTrees Finset
open scoped Classical
variable {A Z : Type*}

def afterDelete (g : A → Z × Z) (z : Z) := VertexConnected g (· ≠ z) (fun _ => True)

theorem closed_agreement {W : Type*} (N : A → External W × External W)
    (z : External W) (closed : afterDelete (markedClosure N (.inl false) (.inl true)) z)
    (c : External W → Bool)
    (align : ∀ e, (N e).1 ≠ z → (N e).2 ≠ z → c (N e).1=c (N e).2)
    (mark : .inl false ≠ z → .inl true ≠ z → c (.inl false)=c (.inl true)) :
    ∀ a, a ≠ z → ∀ b, b ≠ z → c a=c b := by
  apply closed.2 c
  rintro (_|e) _
  · exact mark
  · exact align e

variable {I X : Type*} {B W : I → Type*}
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))

theorem expand_delete_base (nl : ∀ i,(g i).1 ≠ (g i).2)
    (Nconn : ∀ i,Whole (N i))
    (closed : ∀ i z,afterDelete (markedClosure (N i) (.inl false) (.inl true)) z)
    (x : X) (base : afterDelete g x) : afterDelete (expand g N) (.inl x) := by
  classical
  obtain ⟨⟨root,ok⟩,core⟩ := base
  refine ⟨⟨.inl root,Sum.inl_injective.ne ok⟩,?_⟩
  intro c align
  let localC (i : I) := c ∘ port (W := W) g i
  have everywhere (i : I) (a : (g i).1 ≠ x) (b : (g i).2 ≠ x) :
      ∀ u v,localC i u=localC i v := by
    have safe (z : External (W i)) : port g i z ≠ .inl x := by
      rcases z with t|_; swap; exact Sum.inr_ne_inl
      cases t <;> exact Sum.inl_injective.ne (by assumption)
    intro u v
    exact (Nconn i).2 _ (fun e _ _ _ => align ⟨i,e⟩ trivial (safe _) (safe _)) u trivial v trivial
  have coreEq (u : X) (hu : u ≠ x) : c (.inl u)=c (.inl root) :=
    core (c ∘ Sum.inl) (fun i _ a b => everywhere i a b (.inl false) (.inl true)) u hu root ok
  have one (z : X ⊕ Private W) (hz : z ≠ .inl x) : c z=c (.inl root) := by
    rcases z with v|⟨i,w⟩
    · exact coreEq v (fun h => hz (congrArg Sum.inl h))
    · by_cases a : (g i).1 = x
      · have b : (g i).2 ≠ x := fun h => nl i (a.trans h.symm)
        have safe (v : External (W i)) (h : v ≠ .inl false) : port g i v ≠ .inl x := by
          rcases v with t|_; swap; exact Sum.inr_ne_inl
          cases t
          · exact (h rfl).elim
          · exact Sum.inl_injective.ne b
        exact (closed_agreement (N i) (.inl false) (closed i _) (localC i)
          (fun e s t => align ⟨i,e⟩ trivial (safe _ s) (safe _ t)) (fun h => (h rfl).elim)
          (.inr w) Sum.inr_ne_inl (.inl true) (by simp)).trans (coreEq _ b)
      · by_cases b : (g i).2 = x
        · have safe (v : External (W i)) (h : v ≠ .inl true) : port g i v ≠ .inl x := by
            rcases v with t|_; swap; exact Sum.inr_ne_inl
            cases t
            · exact Sum.inl_injective.ne a
            · exact (h rfl).elim
          exact (closed_agreement (N i) (.inl true) (closed i _) (localC i)
            (fun e s t => align ⟨i,e⟩ trivial (safe _ s) (safe _ t)) (fun _ h => (h rfl).elim)
            (.inr w) Sum.inr_ne_inl (.inl false) (by simp)).trans (coreEq _ a)
        · exact (everywhere i a b (.inr w) (.inl false)).trans (coreEq _ a)
  exact fun u hu v hv => (one u hu).trans (one v hv).symm

theorem expand_delete_private (Nconn : ∀ i,Whole (N i))
    (closed : ∀ i z,afterDelete (markedClosure (N i) (.inl false) (.inl true)) z)
    (i : I) (w : W i) (base : VertexConnected g (fun _ => True) (· ≠ i)) :
    afterDelete (expand g N) (.inr ⟨i,w⟩) := by
  classical
  refine ⟨⟨.inl (g i).1,Sum.inl_ne_inr⟩,?_⟩
  intro c align
  let C (k : I) := c ∘ port (W := W) g k
  have other (j : I) (ne : j ≠ i) (u v : External (W j)) : C j u=C j v := by
    have safe (z : External (W j)) : port g j z ≠ .inr ⟨i,w⟩ := by
      rcases z with t|z
      · cases t <;> exact Sum.inl_ne_inr
      · exact fun eq => ne (congrArg Sigma.fst (Sum.inr.inj eq))
    exact (Nconn j).2 _ (fun e _ _ _ => align ⟨j,e⟩ trivial (safe _) (safe _)) u trivial v trivial
  have core (x y : X) : c (.inl x)=c (.inl y) :=
    base.2 (c ∘ Sum.inl) (fun j ne _ _ => other j ne (.inl false) (.inl true)) x trivial y trivial
  have one (z : X ⊕ Private W) (hz : z ≠ .inr ⟨i,w⟩) : c z=c (.inl (g i).1) := by
    rcases z with x|⟨j,b⟩
    · exact core ..
    · by_cases same : j=i
      · subst j
        have safe (z : External (W i)) (h : z ≠ .inr w) : port g i z ≠ .inr ⟨i,w⟩ := by
          rcases z with t|z
          · cases t <;> exact Sum.inl_ne_inr
          · exact fun eq => h (congrArg Sum.inr (by simpa using Sum.inr.inj eq))
        have ne : (Sum.inr b : External (W i)) ≠ .inr w := fun eq => hz (Sum.inr.inj eq ▸ rfl)
        exact closed_agreement (N i) (.inr w) (closed i _) (C i)
          (fun e s t => align ⟨i,e⟩ trivial (safe _ s) (safe _ t)) (fun _ _ => core ..)
          (.inr b) ne (.inl false) Sum.inl_ne_inr
      · exact (other j same (.inr b) (.inl false)).trans (core ..)
  exact fun u hu v hv => (one u hu).trans (one v hv).symm

theorem expanded_biconnected [Fintype I] [Fintype X] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
    (nl : ∀ i,(g i).1 ≠ (g i).2) (hg : BiconnectedOn g univ univ)
    (edgeConn : ∀ i, VertexConnected g (fun _ => True) (· ≠ i)) (Nconn : ∀ i,Whole (N i))
    (closed : ∀ i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ) :
    BiconnectedOn (expand g N) univ univ := by
  have fiberCut (i z) : afterDelete (markedClosure (N i) (.inl false) (.inl true)) z := by
    simpa [afterDelete,alive] using closed i (some z)
  intro z
  rcases z with _|(x|⟨i,w⟩)
  · have full : Whole g := by simpa [Whole,alive] using hg none
    simpa [alive,Whole] using expand_connected g N full Nconn
  · have full : afterDelete g x := by simpa [afterDelete,alive] using hg (some x)
    simpa [alive,afterDelete] using expand_delete_base g N nl Nconn fiberCut x full
  · simpa [alive,afterDelete] using expand_delete_private g N Nconn fiberCut i w (edgeConn i)

end DistinctCycleLengths.Structure
