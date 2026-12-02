module
public import DistinctCycleLengths.StructureMarkedForest

/-! Select the usable tree edges and spokes of a rigid skeleton. A
missing spoke is either the parent mark or an oversized child. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem count_with_mark {A : Type*} {d : ℕ} (s : Finset A) (t : Finset (Fin d))
    (f : A ↪ Fin (d+1)) (cover : ∀a∈s,f a=0 ∨ ∃j∈t,f a=j.succ) : s.card≤t.card+1 := by
  let g : Fin d ↪ Fin (d+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  have sub : s.map f⊆insert 0 (t.map g) := by
    rintro _ h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    rcases cover a ha with eq|⟨j,hj,eq⟩
    · simp [eq]
    · exact mem_insert_of_mem (eq ▸ mem_map_of_mem g hj)
  have card := (card_le_card sub).trans (card_insert_le ..)
  simpa using card

namespace MarkedRim
variable {P : Type} {d n : ℕ} {G : Edges d n} {x y : Fin n} (D : MarkedRigid G x y)
variable (v : Fin D.F.n) (N : P→Network) (idx : Fin d→P) (K : ℕ)
variable (T : SimpleGraph (Off v)) (sub : T≤Deleted D.F.graph v)

def label (e : T.edgeSet) : (Deleted D.F.graph v).edgeSet := ⟨e.val,edgeSet_mono sub e.property⟩
def number (e : T.edgeSet) : Fin (d+1) := rimIndex D v (.inl (label D v T sub e))
theorem number_inj : Function.Injective (number D v T sub) := by
  intro a b eq
  exact Subtype.ext (congrArg (fun z : (Deleted D.F.graph v).edgeSet => z.val) (Sum.inl.inj ((rimIndex D v).injective eq)))

def good (e : T.edgeSet) : Prop := ∃j : Fin d,number D v T sub e=j.succ ∧ (N (idx j)).rank=0
def bad := univ.filter (fun e : T.edgeSet => ¬good D v N idx T sub e)
def mask := T.deleteEdges ((Subtype.val '' (bad D v N idx T sub : Set T.edgeSet)))
theorem mask_le : mask D v N idx T sub≤T := deleteEdges_le _

theorem deleted_eq : removedLabels T (mask D v N idx T sub)=bad D v N idx T sub := by
  ext e
  simp only [removedLabels,mask,edgeSet_deleteEdges,Set.mem_sdiff,mem_filter,mem_univ,true_and,e.property,
    Set.mem_image,SetLike.mem_coe]
  constructor
  · intro h
    by_contra hn
    exact h (by rintro ⟨a,ha,eq⟩; exact hn (Subtype.ext eq ▸ ha))
  · intro he h
    exact h ⟨e,he,rfl⟩

def light := univ.filter (fun i : D.F.graph.neighborSet v => ∃j : Fin d,
  rimIndex D v (.inr i)=j.succ ∧ (N (idx j)).rank≤K)
def high := univ.filter (fun j : Fin d => K<(N (idx j)).rank)

theorem lost_spokes : D.F.graph.degree v ≤ (light D v N idx K).card+(high N idx K).card+1 := by
  let l := light D v N idx K
  let s := univ\l
  let f : D.F.graph.neighborSet v ↪ Fin (d+1) := ⟨fun i => rimIndex D v (.inr i), (rimIndex D v).injective.comp Sum.inr_injective⟩
  have h : s.card≤(high N idx K).card+1 := by
    apply count_with_mark s _ f
    intro i hi
    by_cases zero : f i=0
    · exact Or.inl zero
    · let j := (f i).pred zero
      have eq : f i=j.succ := (Fin.succ_pred _ zero).symm
      refine Or.inr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
      exact lt_of_not_ge (fun small => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,j,eq,small⟩))
  have all := card_sdiff_add_card_eq_card (subset_univ l)
  rw [card_univ,D.F.graph.card_neighborSet_eq_degree] at all
  change s.card+l.card=_ at all
  change _ ≤ l.card+_+1
  omega

def forest (ht : T.IsTree) : MarkedForest D v N idx K where
  F := mask D v N idx T sub
  sub := (mask_le D v N idx T sub).trans sub
  acyclic := ht.isAcyclic.anti (mask_le D v N idx T sub)
  light := light D v N idx K
  baseGood e := by
    let a : T.edgeSet := ⟨e.val,edgeSet_mono (mask_le D v N idx T sub) e.property⟩
    have yes : a∉bad D v N idx T sub := by
      rw [←deleted_eq]
      exact fun h => (mem_filter.mp h).2 e.property
    exact Classical.not_not.mp (fun deny => yes (mem_filter.mpr ⟨mem_univ _,deny⟩))
  spokeGood _ h := (mem_filter.mp h).2

end MarkedRim
end DistinctCycleLengths.Structure
