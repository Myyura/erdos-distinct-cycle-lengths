module
public import DistinctCycleLengths.StructureSeriesParallelTransfer
public import DistinctCycleLengths.StructureTransferEmbedding

/-! A subgraph embedding of skeletons gives a rooted transfer of their
expanded networks, including independently reversed skeleton edges. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount
open scoped Classical
local instance (priority := 3000) expansionEmbeddingDecEq {ι : Type*} {K : ι→Type*} : DecidableEq (Private K) := Classical.decEq _
variable {I X J Y : Type*} [Fintype I]
variable {B W : I→Type*} [∀i,Fintype (B i)]
variable {g h : I→X×X} (N : (i:I)→B i→External (W i)×External (W i))

theorem expansion_orient_flow (orient : ∀ i,SameEnds (g i) (h i)) (u v : X) (s : Finset (Private B)) (p : ZMod 2) :
    Flow (expand g N) (.inl u) (.inl v) s p ↔ Flow (expand h N) (.inl u) (.inl v) s p := by
  have eq (c : X→ZMod 2) (i) : c (g i).1+c (g i).2 = c (h i).1+c (h i).2 := by
    rcases orient i with e|e <;> simp [e,add_comm]
  simp only [expansion_flow_iff,eq]

def expansion_orient (orient : ∀i,SameEnds (g i) (h i)) (u v : X) :
    OpenTransfer (expand g N) (.inl u) (.inl v) (expand h N) (.inl u) (.inl v) := by
  let gr (e : Private B) : Finset (Private B) := {e}
  have same (s : Finset (Private B)) : s.biUnion gr=s := by ext; simp [gr]
  refine ⟨gr,fun _ => singleton_nonempty _,fun _ _ ne => by simpa [gr],?_,?_⟩
  · intro s p h; exact (same s).symm ▸ (expansion_orient_flow N orient u v s p).mp h
  · intro s t p sub h; exact ⟨t,same s ▸ sub,(same t).symm,(expansion_orient_flow N orient u v t p).mpr h⟩

variable {source : I→X×X} {target : J→Y×Y} {D Z : J→Type*}
variable (M : (j:J)→D j→External (Z j)×External (Z j))
def restrictExpansion (e : I ↪ J) : EndpointEmbedding (expand (fun i => target (e i)) (fun i => M (e i))) (expand target M) where
  edge := ⟨fun z => ⟨e z.1,z.2⟩,by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    obtain rfl : i=j := e.injective (congrArg Sigma.fst eq)
    exact congrArg (Sigma.mk _) (sigma_mk_injective eq)⟩
  vertex := Function.Embedding.sumMap (Function.Embedding.refl _)
    ⟨fun z => ⟨e z.1,z.2⟩,by
      rintro ⟨i,b⟩ ⟨j,c⟩ eq
      obtain rfl : i=j := e.injective (congrArg Sigma.fst eq)
      exact congrArg (Sigma.mk _) (sigma_mk_injective eq)⟩
  incidence := by
    rintro ⟨i,b⟩; left
    have lift (z : External (Z (e i))) : Sum.map id (fun x : (i:I) × Z (e i) => (⟨e x.1,x.2⟩ : Private Z))
      (port (fun i => target (e i)) i z) = port target (e i) z := by rcases z with (_|_)|z <;> rfl
    exact Prod.ext (lift (M (e i) b).1) (lift (M (e i) b).2)

def injectVertices (v : X ↪ Y) : EndpointEmbedding (expand g N) (expand (fun i => onEnds v (g i)) N) where
  edge := Function.Embedding.refl _
  vertex := Function.Embedding.sumMap v (Function.Embedding.refl _)
  incidence := by
    rintro ⟨i,b⟩; left
    have lift (z : External (W i)) : Sum.map v id (port g i z) = port (fun i => onEnds v (g i)) i z := by rcases z with (_|_)|z <;> rfl
    exact Prod.ext (lift (N i b).1) (lift (N i b).2)

variable [∀j,Fintype (D j)]
def EndpointEmbedding.expandTransfer (L : EndpointEmbedding source target) (u v : X) :
    OpenTransfer (expand source (fun i => M (L.edge i))) (.inl u) (.inl v)
      (expand target M) (.inl (L.vertex u)) (.inl (L.vertex v)) :=
  (((injectVertices (g:=source) (fun i => M (L.edge i)) L.vertex).openTransfer (.inl u) (.inl v)).trans
    (expansion_orient (fun i => M (L.edge i)) L.incidence (L.vertex u) (L.vertex v))).trans
    ((restrictExpansion M L.edge).openTransfer (.inl (L.vertex u)) (.inl (L.vertex v)))

end DistinctCycleLengths.Structure
