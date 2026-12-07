module
public import DistinctCycleLengths.V2TwoSumCycles
public import DistinctCycleLengths.V2CyclePayment

/-! The actual two-state payment on a two-sum. The child row partitions are
computed from membership of the virtual edge, and the parent row uses the
original edge names on both shores. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoSum
open Finset Structure Mesh.EarCount TwoState
open scoped Classical
noncomputable section
attribute [local instance 3000] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace PartRows
variable {A W : Type} {h : Option A → W × W} (P : Payment h)
abbrev Old := {i : P.I // none ∉ P.edges i}
abbrev Mark := {i : P.I // none ∈ P.edges i}
def realEdges (i : P.I) := eraseNone (P.edges i)

theorem old_eq (i : Old P) : marked false (realEdges P i) = P.edges i := by
  simp [marked,realEdges,i.property]

theorem mark_eq (i : Mark P) : marked true (realEdges P i) = P.edges i := by
  simp [marked,realEdges,i.property]

theorem old_inj : Function.Injective (fun i : Old P => realEdges P i) := by
  intro i j eq
  exact Subtype.ext (P.unique ((old_eq P i).symm.trans ((congrArg (marked false) eq).trans (old_eq P j))))

theorem mark_inj : Function.Injective (fun i : Mark P => realEdges P i) := by
  intro i j eq
  exact Subtype.ext (P.unique ((mark_eq P i).symm.trans ((congrArg (marked true) eq).trans (mark_eq P j))))

theorem part_sum (f : P.I → ℝ) : (∑ i : Old P, f i) + (∑ i : Mark P, f i) = ∑ i, f i := by
  rw [add_comm]
  convert! Fintype.sum_subtype_add_sum_subtype (fun i => none ∈ P.edges i) f using 4

theorem virtual_weight (s : Fin 2) : ∑ i : Mark P, (P.label i s).weight = P.load s none := by
  unfold Payment.load
  rw [← part_sum P (fun i => if none ∈ P.edges i then (P.label i s).weight else 0)]
  rw [sum_eq_zero (fun (i : Old P) _ => ite_eq_right_iff.mpr (fun bad => (i.property bad).elim)),zero_add]
  apply sum_congr rfl
  intro i _
  simp [i.property]

end PartRows
open PartRows

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {G : E → V × V} (D : PhysicalSplit G) (L : Payment D.leftEnds) (R : Payment D.rightEnds)

abbrev Index := Old L ⊕ (Old R ⊕ (Mark L × Mark R))

def outputEdges : Index D L R → Finset E
  | .inl i => splice D (realEdges L i) ∅
  | .inr (.inl j) => splice D ∅ (realEdges R j)
  | .inr (.inr (i,j)) => splice D (realEdges L i) (realEdges R j)

def outputLabel : Index D L R → Fin 2 → Label
  | .inl i,s => L.label i s
  | .inr (.inl j),s => R.label j s
  | .inr (.inr (i,j)),s => join 1 2 (L.label i s) (R.label j s)

theorem output_valid (i : Index D L R) : Circuit G (outputEdges D L R i) := by
  rcases i with i|j|⟨i,j⟩
  · exact left_circuit D _ ((old_eq L i).symm ▸ L.valid i)
  · exact right_circuit D _ ((old_eq R j).symm ▸ R.valid j)
  · exact through_circuit D _ _ ((mark_eq L i).symm ▸ L.valid i) ((mark_eq R j).symm ▸ R.valid j)

private theorem nonempty_mark {B Z : Type} [Fintype B] [Fintype Z] [DecidableEq B] [DecidableEq Z]
    {g : B → Z × Z} (d : PhysicalSplit g) (P : Payment d.leftEnds) (i : Mark P) :
    (realEdges P i).Nonempty := by
  by_contra! emp
  have eq := mark_eq P i
  rw [emp] at eq
  have c := (eq.symm ▸ P.valid i.val).2.1
  have z := c (fun w => if w.val=d.a then 1 else 0)
  simp [moment,marked,insertNone,PhysicalSplit.leftEnds,PhysicalSplit.port₁,PhysicalSplit.port₂,augment,d.distinct.symm] at z

private theorem nonempty_old {B Z : Type} {g : Option B → Z × Z} (P : Payment g) (i : Old P) :
    (realEdges P i).Nonempty := by simpa [← old_eq P i,marked] using (P.valid i.val).1

theorem output_unique : Function.Injective (outputEdges D L R) := by
  rintro (i|j|⟨i,j⟩) (i'|j'|⟨i',j'⟩) eq <;> obtain ⟨a,b⟩ := (splice_inj D).mp eq
  · exact congrArg Sum.inl (old_inj L a)
  · exact ((nonempty_old L i).ne_empty a).elim
  · exact ((nonempty_mark D.flip R j').ne_empty b.symm).elim
  · exact ((nonempty_old R j).ne_empty b).elim
  · exact congrArg (fun z => Sum.inr (Sum.inl z)) (old_inj R b)
  · exact ((nonempty_mark D L i').ne_empty a.symm).elim
  · exact ((nonempty_mark D.flip R j).ne_empty b).elim
  · exact ((nonempty_mark D L i).ne_empty a).elim
  · exact congrArg (fun z => Sum.inr (Sum.inr z)) (Prod.ext (mark_inj L a) (mark_inj R b))

def assemble : Payment G where
  I := Index D L R
  finite := inferInstance
  edges := outputEdges D L R
  valid := output_valid D L R
  unique := output_unique D L R
  label := outputLabel D L R

private theorem product_load {I J : Type*} [Fintype I] [Fintype J]
    (x : I → Label) (y : J → Label) (M : I → Prop) [DecidablePred M]
    (unit : ∑ j, (y j).weight=1) :
    (∑ i, ∑ j, if M i then (join 1 2 (x i) (y j)).weight else 0) =
      ∑ i, if M i then (x i).weight else 0 := by
  apply sum_congr rfl
  intro i _
  by_cases h : M i <;> simp [h,join,← mul_sum,unit]

theorem left_load (unit : R.UnitLoads) (s : Fin 2) (e : ↥D.left.edges) :
    (assemble D L R).load s e.val = L.load s (some e) := by
  change (∑ i, if e.val∈outputEdges D L R i then (outputLabel D L R i s).weight else 0) = _
  rw [Payment.load,←part_sum L]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,outputEdges,outputLabel,mem_left,
    notMem_empty,ite_false,sum_const_zero,zero_add,realEdges,mem_eraseNone]
  congr 1
  apply product_load
  exact (virtual_weight R s).trans (unit s none)

theorem right_load (unit : L.UnitLoads) (s : Fin 2) (e : ↥D.right.edges) :
    (assemble D L R).load s e.val = R.load s (some e) := by
  change (∑ i, if e.val∈outputEdges D L R i then (outputLabel D L R i s).weight else 0) = _
  rw [Payment.load,←part_sum R]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,outputEdges,outputLabel,mem_right,
    notMem_empty,ite_false,sum_const_zero,zero_add,realEdges,mem_eraseNone]
  congr 1
  rw [sum_comm]
  convert product_load (fun i : Mark R => R.label i s) (fun j : Mark L => L.label j s)
    (fun i => some e ∈ R.edges i) ((virtual_weight L s).trans (unit s none)) using 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp [join,mul_comm]

theorem intercept (ll : L.UnitLoads) (rr : R.UnitLoads) (s : Fin 2) :
    (assemble D L R).height s = L.height s + R.height s - 2 := by
  change (∑ i, (outputLabel D L R i s).height) = _ + _ - 2
  unfold Payment.height
  rw [←part_sum L,←part_sum R]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,outputLabel]
  have e := (two_sum_budget univ univ (fun i : Mark L => L.label i s)
    (fun j : Mark R => R.label j s) ((virtual_weight L s).trans (ll s none))
      ((virtual_weight R s).trans (rr s none))).2
  rw [e]
  ring

theorem coverage (μ : Fin 2 → ℝ) (prob : ∑ s, μ s=1) (A : (Fin 2 → Label) → Prop)
    (stable : ∀ x y, A x → A y → A (fun s => join 1 2 (x s) (y s))) :
    Coverage D.leftEnds μ A → Coverage D.rightEnds μ A → Coverage G μ A := by
  rintro ⟨X,lx,ax,px⟩ ⟨Y,ly,ay,py⟩
  refine ⟨assemble D X Y,?_,?_,?_⟩
  · intro s e
    have incl : e∈D.left.edges ∪ D.right.edges := D.edgeCover ▸ mem_univ _
    rcases mem_union.mp incl with le|ri
    · exact (left_load D X Y ly s ⟨e,le⟩).trans (lx s _)
    · exact (right_load D X Y lx s ⟨e,ri⟩).trans (ly s _)
  · rintro (i|j|⟨i,j⟩)
    · exact ax i
    · exact ay j
    · exact stable _ _ (ax i) (ay j)
  · change _ ≤ ∑ s, μ s * (assemble D X Y).height s
    simp_rw [intercept D X Y lx ly,mul_sub,mul_add]
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,prob,one_mul]
    have eq := D.euler_rank
    have e : ((Fintype.card (Option ↥D.left.edges):ℝ)-Fintype.card ↥D.left.verts+1) +
        ((Fintype.card (Option ↥D.right.edges):ℝ)-Fintype.card ↥D.right.verts+1) =
        ((Fintype.card E:ℝ)-Fintype.card V+1)+1 := by exact_mod_cast eq
    unfold Payment.Pays at px py
    change 2*((Fintype.card (Option ↥D.right.edges):ℝ)-Fintype.card ↥D.right.verts+1) ≤ _ at py
    linarith only [px,py,e]

end
end DistinctCycleLengths.V2.TwoSum
