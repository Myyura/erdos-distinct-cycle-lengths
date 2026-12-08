module
public import DistinctCycleLengths.V2KernelCharacterLoads
public import DistinctCycleLengths.SeedLabels
public import DistinctCycleLengths.RigidEdgeDeletion

/-! The dense deletion estimate on arbitrary labellings, with the
children taken on the actual edge-deleted simple graphs. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.Subdivision Mesh.EarCount SimpleGraph RigidApex
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E V F U : Type} {g : E → V × V} {h : F → U × U}
abbrev CircuitIndex (g : E → V × V) := {S : Finset E // Circuit g S}

def BareWeights [Fintype E] [Fintype V] (g : E → V × V) : Prop :=
  ∃ w : CircuitIndex g → ℝ,(∀ c,0≤w c ∧ w c≤1/2) ∧
    (∀ e,(∑ c,if e∈c.val then w c else 0)=1) ∧
    (3398/1557:ℝ)*((Fintype.card E:ℝ)-Fintype.card V+1) ≤ ∑ c,entropyValue (w c)

def circuitEquiv (L : Relabelling g h) : CircuitIndex g ≃ CircuitIndex h where
  toFun c := ⟨c.val.map L.edge.toEmbedding,L.circuit _ c.property⟩
  invFun c := ⟨c.val.map L.edge.symm.toEmbedding,L.symm.circuit _ c.property⟩
  left_inv c := by apply Subtype.ext;ext e;simp
  right_inv c := by apply Subtype.ext;ext e;simp

theorem bare_relabelling [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (L : Relabelling g h) (source : BareWeights g) : BareWeights h := by
  obtain ⟨w,bnd,unit,score⟩ := source
  let p := circuitEquiv L
  refine ⟨w ∘ p.symm,fun c => bnd _,fun f => ?_,?_⟩
  · obtain ⟨e,rfl⟩ := L.edge.surjective f
    rw [←p.sum_comp]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    apply Eq.trans _ (unit e)
    apply sum_congr rfl
    intro c _
    have mem : L.edge e∈(p c).val ↔ e∈c.val := mem_map' (f:=L.edge.toEmbedding)
    simp_rw [mem]
  · rw [←p.sum_comp]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,←Fintype.card_congr L.edge,
      ←Fintype.card_congr L.vert] using score

theorem bare_numbered_iff (d : KernelDiagram) : BareWeights d.graph ↔ d.hasEntropyWeights := by
  let p : CircuitIndex d.graph ≃ ↥(cycles d.graph) := {
    toFun := fun c => ⟨c.val,(mem_cycles_iff ..).mpr ((abstract_circuit_iff ..).mp c.property)⟩
    invFun := fun c => ⟨c.val,(abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp c.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  constructor
  · rintro ⟨w,bnd,unit,score⟩
    refine ⟨w ∘ p.symm,fun c => bnd _,fun e => ?_,?_⟩
    · rw [←p.sum_comp]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      apply Eq.trans _ (unit e)
      apply sum_congr rfl
      intro c _
      by_cases h : e∈c.val <;> simp [p,h]
    · rw [←p.sum_comp]
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,Fintype.card_fin] using score
  · rintro ⟨w,bnd,unit,score⟩
    refine ⟨w ∘ p,fun c => bnd _,fun e => ?_,?_⟩
    · rw [←p.symm.sum_comp]
      simp only [Function.comp_apply]
      apply Eq.trans _ (unit e)
      apply sum_congr rfl
      intro c _
      by_cases h : e∈c.val <;> simp [p,h]
    · rw [←p.symm.sum_comp]
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Fintype.card_fin] using score

namespace Deletion

/-- The same reconstructed weights occur in the full character constraint
and the entropy estimate. The source on each deletion is specified explicitly. -/
theorem dense_core_weights (d : KernelDiagram) (enough : 2≤d.m) (nv : 1≤d.n)
    (v : ∀ e,Child d.graph e → ℝ)
    (nonneg : ∀ e c,0≤v e c)
    (lu : ∀ e (f : Survives e),(∑ c,if f∈c.val then v e c else 0)=1)
    (bd : ∀ e,(3398/1557:ℝ)*((Fintype.card (Survives e):ℝ)-d.n+1)≤∑ c,entropyValue (v e c))
    (girth : ∀ c : Actual d.graph,3≤c.val.card) (dense : 3*((d.n:ℝ)-1)≤d.m) :
    let w := deletionMean d.graph (fun e => extend d.graph e (v e))
    (∀ c,0≤w c) ∧ (∀ f,(∑ c,if f∈c.val then w c else 0)=1) ∧
    (3398/1557:ℝ)*(d.m-(d.n:ℝ)+1)≤∑ c,entropyValue (w c) := by
  let G := d.graph
  let u (e) := extend G e (v e)
  have pos (e c) : 0≤u e c := by
    unfold u extend
    split <;> first | exact nonneg .. | rfl
  have zero (e c) (inside : e∈c.val) : u e c=0 := by simp [u,extend,inside]
  have load (e f : Fin d.m) (ne : e≠f) : (∑ c,if f∈c.val then u e c else 0)=1 := by
    let F (c : Actual G) (x : ℝ) := if f∈c.val then x else 0
    have trans := total G e (v e) F (fun c => by simp [F])
    change (∑ c,F c (extend G e (v e) c))=1
    rw [trans,←lu e ⟨f,ne.symm⟩]
    apply sum_congr rfl
    intro t _
    have eq : f∈((map G e t).val).val ↔ (⟨f,ne.symm⟩ : Survives e)∈t.val :=
      mem_map' (f:=Function.Embedding.subtype _) (a:=⟨f,ne.symm⟩)
    simp [F,eq]
  have sums (e) : (∑ c,entropyValue (u e c))=∑ t,entropyValue (v e t) :=
    total G e (v e) (fun _ x => entropyValue x) (by simp [entropyValue])
  have a : 0<alpha := by norm_num [alpha,beta,kappa]
  have factor : alpha*(3398/1557:ℝ)=2 := by norm_num [alpha,beta,kappa]
  have budget (e : Fin d.m) : 2*((d.m:ℝ)-d.n)≤alpha*∑ c,entropyValue (u e c) := by
    have card : Fintype.card (Survives e) = d.m-1 := by simp [Survives,Fintype.card_subtype_compl]
    have b := mul_le_mul_of_nonneg_left (bd e) a.le
    rw [←mul_assoc,factor,card,Nat.cast_sub (by omega : 1≤d.m),Nat.cast_one] at b
    rw [sums e]
    linarith only [b]
  refine ⟨fun c => div_nonneg (sum_nonneg fun e _ => pos e c)
    (by exact_mod_cast (by omega : 0≤(d.m:ℤ)-1)),
    deletion_load G u enough zero load,?_⟩
  apply le_of_mul_le_mul_left (a:=alpha) _ a
  rw [←mul_assoc,factor]
  exact dense_deletion G u enough nv pos zero load budget girth dense

theorem dense_weights (d : KernelDiagram) (enough : 2≤d.m) (nv : 1≤d.n)
    (v : ∀ e,Child d.graph e → ℝ)
    (bnd : ∀ e c,0≤v e c ∧ v e c≤1/2)
    (lu : ∀ e (f : Survives e),(∑ c,if f∈c.val then v e c else 0)=1)
    (bd : ∀ e,(3398/1557:ℝ)*((Fintype.card (Survives e):ℝ)-d.n+1)≤∑ c,entropyValue (v e c))
    (girth : ∀ c : Actual d.graph,3≤c.val.card) (dense : 3*((d.n:ℝ)-1)≤d.m) :
    let w := deletionMean d.graph (fun e => extend d.graph e (v e))
    (∀ c,0≤w c ∧ w c≤1/2) ∧ (∀ f,(∑ c,if f∈c.val then w c else 0)=1) ∧
    (3398/1557:ℝ)*(d.m-(d.n:ℝ)+1)≤∑ c,entropyValue (w c) := by
  let u e := extend d.graph e (v e)
  obtain ⟨p,unit,score⟩ := dense_core_weights d enough nv v (fun e c => (bnd e c).1) lu bd girth dense
  have small (e c) : u e c≤1/2 := by
    unfold u extend
    split <;> first | exact (bnd ..).2 | norm_num
  have zero (e c) (hit : e∈c.val) : u e c=0 := by simp [u,extend,hit]
  exact ⟨fun c => ⟨p c,deletion_half d.graph u enough zero small c⟩,unit,score⟩

theorem dense_bare (d : KernelDiagram) (enough : 2≤d.m) (nv : 1≤d.n)
    (children : ∀ e,BareWeights (erased d.graph e)) (girth : ∀ c : Actual d.graph,3≤c.val.card)
    (dense : 3*((d.n:ℝ)-1)≤d.m) : d.hasEntropyWeights := by
  choose v bnd lu bd using children
  refine ⟨_,dense_weights d enough nv v bnd ?_ (by simpa only [Fintype.card_fin] using bd) girth dense⟩
  intro e f
  apply Eq.trans _ (lu e f)
  apply sum_congr rfl
  intro c _
  by_cases hit : f∈c.val <;> simp [hit]

end Deletion

end
end DistinctCycleLengths.V2.TwoState.Hull
