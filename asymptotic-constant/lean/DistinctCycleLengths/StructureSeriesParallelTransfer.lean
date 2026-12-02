module
public import DistinctCycleLengths.StructureExpansionFlow

/-! Simultaneous substitution of rooted transfers in the children of any
skeleton. This applies to both series and parallel nodes. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local instance (priority := 3000) seriesParallelTransferDecEq {ι : Type*} {K : ι→Type*} : DecidableEq (Private K) := Classical.decEq _
variable {I X : Type*} [Fintype I] {B W D Z : I→Type*} [∀i,Fintype (B i)] [∀i,Fintype (D i)]
variable (g : I→X×X)
variable (N : (i:I)→B i→External (W i) × External (W i))
variable (M : (i:I)→D i→External (Z i) × External (Z i))

theorem expansion_flow_of (u v : X) (s : Finset (Private B)) (p : ZMod 2) (w : I→ZMod 2)
    (f : ∀i,Flow (N i) (.inl false) (.inl true) (privateFiber s i) (w i))
    (h : ∀ c : X→ZMod 2,∑ i,w i*(c (g i).1+c (g i).2)=p*(c u+c v)) :
    Flow (expand g N) (.inl u) (.inl v) s p := by
  intro c
  rw [expandMoment]
  simp_rw [fun i => f i (c ∘ port g i)]
  exact h (c ∘ Sum.inl)

variable (L : ∀ i,OpenTransfer (N i) (.inl false) (.inl true) (M i) (.inl false) (.inl true))

def expansionGroup (e : Private B) : Finset (Private D) :=
  ((L e.1).group e.2).map ⟨Sigma.mk e.1,sigma_mk_injective⟩

omit [∀i,Fintype (D i)] in
theorem expansionGroup_union (s : Finset (Private B)) :
    s.biUnion (expansionGroup N M L) =
      univ.sigma (fun i => (privateFiber s i).biUnion (L i).group) := by
  ext ⟨i,e⟩
  simp only [mem_sigma,mem_univ,true_and,mem_biUnion,mem_privateFiber]
  constructor
  · rintro ⟨⟨j,b⟩,hb,hm⟩
    obtain ⟨z,hz,eq⟩ := mem_map.mp hm
    obtain rfl : j=i := congrArg Sigma.fst eq
    obtain rfl : z=e := sigma_mk_injective eq
    exact ⟨b,hb,hz⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨⟨i,b⟩,hb,mem_map_of_mem _ he⟩

def OpenTransfer.expand (u v : X) : OpenTransfer (RigidApex.expand g N) (.inl u) (.inl v)
    (RigidApex.expand g M) (.inl u) (.inl v) where
  group := expansionGroup N M L
  nonempty e := ((L e.1).nonempty e.2).map
  disjoint := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne
    apply disjoint_left.mpr
    rintro _ ha hb
    obtain ⟨c,hc,rfl⟩ := mem_map.mp ha
    obtain ⟨d,hd,eq⟩ := mem_map.mp hb
    obtain rfl : j=i := congrArg Sigma.fst eq
    obtain rfl : d=c := sigma_mk_injective eq
    exact disjoint_left.mp ((L j).disjoint b a (fun same => ne (by subst b; rfl))) hd hc
  forward := by
    intro s p init
    obtain ⟨child,spine⟩ := (expansion_flow_iff g N u v s p).mp init
    apply expansion_flow_of g M u v _ p (coefficient N s) _ spine
    intro i
    have eq : privateFiber (s.biUnion (expansionGroup N M L)) i=(privateFiber s i).biUnion (L i).group := by
      ext b; simp [expansionGroup_union]
    exact (congrArg (fun t => Flow (M i) (.inl false) (.inl true) t (coefficient N s i)) eq).mpr ((L i).forward _ _ (child i))
  backward := by
    intro s t p sub target
    obtain ⟨child,spine⟩ := (expansion_flow_iff g M u v t p).mp target
    have small (i) : privateFiber t i⊆(privateFiber s i).biUnion (L i).group := by
      intro b hb
      have h := sub (mem_privateFiber.mp hb)
      have hin : (⟨i,b⟩ : Private D)∈univ.sigma (fun j => (privateFiber s j).biUnion (L j).group) :=
        (congrArg (fun t : Finset (Private D) => (⟨i,b⟩ : Private D)∈t) (expansionGroup_union N M L s)).mp h
      exact (mem_sigma.mp hin).2
    choose z zs code flow using fun i => (L i).backward _ _ _ (small i) (child i)
    let S := univ.sigma z
    have recover (i) : privateFiber S i=z i := by ext b; simp [S]
    refine ⟨S,?_,?_,?_⟩
    · rintro ⟨i,b⟩ hb
      exact mem_privateFiber.mp (zs i (mem_sigma.mp hb).2)
    · apply Eq.trans _ (expansionGroup_union N M L S).symm
      ext ⟨i,b⟩
      rw [mem_sigma,recover,←code]
      simp
    · apply expansion_flow_of g N u v S p _ _ spine
      intro i; rw [recover]; exact flow i

end DistinctCycleLengths.Structure
