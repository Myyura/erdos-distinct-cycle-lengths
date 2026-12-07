module
public import DistinctCycleLengths.V2ThreeCutPayment
public import DistinctCycleLengths.V2CyclePayment

/-! A payment on an arbitrary cubic cap has four possible port sets.
Sorting its actual cycles by this set gives exactly the rows used in the
three-edge-cut gluing formula. -/
@[expose] public section
namespace DistinctCycleLengths.V2.ThreeCut
open Finset Mesh.EarCount TwoState
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def channel (K : Finset (Fin 3)) : Option (Fin 3) :=
  if K=∅ then none else if 0∉K then some 0 else if 1∉K then some 1 else some 2

private theorem valid_channel : ∀ K : Finset (Fin 3), Even K.card → ports (channel K)=K := by decide
private theorem channel_ports : ∀ k : Option (Fin 3), channel (ports k)=k := by decide

attribute [local instance 3000] Classical.propDecidable
variable {E V : Type} {g : E → V × V} {u : Fin 3 → V}

namespace CapPayment
variable (D : Payment (cap g u))

def group (i : D.I) := channel (D.edges i).toRight
abbrev Member (k : Option (Fin 3)) := {i : D.I // group D i=k}

theorem port_set (i : D.I) : ports (group D i)=(D.edges i).toRight := by
  apply valid_channel
  apply ports_even g u (D.edges i).toLeft _
  simpa only [toLeft_disjSum_toRight] using (D.valid i).2.1

theorem recover {k : Option (Fin 3)} (i : Member D k) :
    (D.edges i.val).toLeft.disjSum (ports k) = D.edges i.val := by
  have eq := (congrArg ports i.property).symm.trans (port_set D i.val)
  rw [eq,toLeft_disjSum_toRight]

def rows (s : Fin 2) : Rows g u where
  I := Member D
  finite _ := inferInstance
  inside _ i := (D.edges i.val).toLeft
  valid _ i := by rw [recover D i]; exact D.valid i.val
  label _ i := D.label i.val s

theorem partition (f : D.I → ℝ) :
    (∑ k, ∑ i : Member D k, f i.val)=∑ i, f i := by
  simpa only [Fintype.sum_sigma,Equiv.sigmaFiberEquiv_apply] using
    (Equiv.sigmaFiberEquiv (group D)).sum_comp f

theorem heights (s : Fin 2) : (rows D s).heights = D.height s := by
  simpa only [Rows.heights,rows,Payment.height,Fintype.sum_option] using partition D fun i => (D.label i s).height

theorem inner (s : Fin 2) (e : E) : (rows D s).innerLoad e=D.load s (.inl e) := by
  simpa only [Rows.innerLoad,rows,Payment.load,Fintype.sum_option,mem_toLeft] using
    partition D fun i => if Sum.inl e ∈ D.edges i then (D.label i s).weight else 0

theorem port (s : Fin 2) (p : Fin 3) : (rows D s).portLoad p=D.load s (.inr p) := by
  rw [Payment.load,←partition D]
  have term (k) (i : Member D k) :
      (Sum.inr p ∈ D.edges i.val) ↔ p ∈ ports k := by rw [←recover D i]; simp
  simp_rw [term]
  simp only [Fintype.sum_option,ports,notMem_empty,ite_false,sum_const_zero,zero_add,
    mem_erase,mem_univ,and_true,Rows.portLoad,Rows.marginal,rows]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

theorem inside_inj (k) :
    Function.Injective (fun i : Member D k => (D.edges i.val).toLeft) := by
  intro i j eq
  apply Subtype.ext
  apply D.unique
  rw [←recover D i,←recover D j]
  exact congrArg (fun X => X.disjSum (ports k)) eq

theorem old_nonempty (i : Member D none) : (D.edges i.val).toLeft.Nonempty := by
  have h := (D.valid i.val).1
  rw [←recover D i] at h
  simpa [ports] using h

end CapPayment
variable {A X : Type} {h : A → X × X} {v : Fin 3 → X}
open CapPayment

private theorem ports_inj : Function.Injective ports := fun _ _ eq => by
  simpa only [channel_ports] using congrArg channel eq

variable (D : Payment (cap g u)) (F : Payment (cap h v))

theorem output_unique : Function.Injective (Rows.edges (rows D 0) (rows F 0)) := by
  rintro (i|j|⟨k,i,j⟩) (l|r|⟨k',l,r⟩) eq
  all_goals simp only [Rows.edges,splice,disjSum_inj,rows] at eq
  · exact congrArg Sum.inl ((inside_inj D none) eq.1.1)
  · exact ((old_nonempty D i).ne_empty eq.1.1).elim
  · exact ((ports_nonempty k').ne_empty eq.2.symm).elim
  · exact ((old_nonempty F j).ne_empty eq.1.2).elim
  · exact congrArg (fun z => Sum.inr (Sum.inl z)) ((inside_inj F none) eq.1.2)
  · exact ((ports_nonempty k').ne_empty eq.2.symm).elim
  · exact ((ports_nonempty k).ne_empty eq.2).elim
  · exact ((ports_nonempty k).ne_empty eq.2).elim
  · have e : k=k' := Option.some.inj (ports_inj eq.2)
    subst k'
    have left := inside_inj D (some k) eq.1.1
    have right := inside_inj F (some k) eq.1.2
    subst l
    subst r
    rfl

def assemble : Payment (joined g h u v) where
  I := Rows.JoinedIndex (rows D 0) (rows F 0)
  finite := inferInstance
  edges := Rows.edges (rows D 0) (rows F 0)
  valid := Rows.actual_circuit (rows D 0) (rows F 0)
  unique := output_unique D F
  label i s := Rows.value (rows D s) (rows F s) i

theorem coverage [Fintype E] [Fintype A] [Fintype V] [Fintype X]
    (μ : Fin 2 → ℝ) (prob : ∑ s, μ s=1) (Allowed : (Fin 2 → Label) → Prop)
    (stable : ∀ x y, Allowed x → Allowed y → Allowed (fun s => join 2 (16/3) (x s) (y s))) :
    Coverage (cap g u) μ Allowed → Coverage (cap h v) μ Allowed → Coverage (joined g h u v) μ Allowed := by
  rintro ⟨L,ll,al,pl⟩ ⟨R,lr,ar,pr⟩
  have unitL s p := (port L s p).trans (ll s _)
  have unitR s p := (port R s p).trans (lr s _)
  refine ⟨assemble L R,?_,?_,?_⟩
  · intro s e
    have same : (assemble L R).load s e=(rows L s).outputLoad (rows R s) e := by
      unfold Payment.load Rows.outputLoad assemble
      apply sum_congr rfl
      intro i _
      rcases i with i|j|⟨k,i,j⟩ <;> simp only [Rows.edges,rows,Rows.value]
    rw [same]
    rcases e with (a|b)|p
    · exact ((Rows.left_load _ _ (unitR s) a).trans (inner L s a)).trans (ll s _)
    · exact ((Rows.right_load _ _ (unitL s) b).trans (inner R s b)).trans (lr s _)
    · exact Rows.cut_load _ _ (unitL s) (unitR s) p
  · rintro (i|j|⟨k,i,j⟩)
    · exact al i.val
    · exact ar j.val
    · exact stable _ _ (al i.val) (ar j.val)
  · have height (s) : (assemble L R).height s=L.height s+R.height s-4 := by
      have eq := Rows.intercept (rows L s) (rows R s) (unitL s) (unitR s)
      rw [heights,heights] at eq
      apply Eq.trans _ eq
      unfold Payment.height assemble
      apply sum_congr rfl
      intro i _
      rfl
    change _ ≤ ∑ s, μ s*(assemble L R).height s
    simp_rw [height,mul_sub,mul_add]
    rw [sum_sub_distrib,sum_add_distrib,←sum_mul,prob,one_mul]
    simp only [Payment.Pays,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_one] at pl pr ⊢
    linarith only [pl,pr]

end
end DistinctCycleLengths.V2.ThreeCut
