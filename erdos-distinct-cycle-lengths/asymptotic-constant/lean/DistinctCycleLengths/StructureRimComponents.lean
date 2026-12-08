module
public import DistinctCycleLengths.StructureForestComponents
public import DistinctCycleLengths.StructureSpineExpansion
public import DistinctCycleLengths.StructureMarkedRimIndices

/-! The retained stations in each component of a pruned rigid rim. The
component tree, sites, child owners, and map into the full rim-and-spokes
skeleton are explicit. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph RigidApex TwoTrees Mesh.EarCount NetworkBudget
open scoped Classical
variable {V I P : Type} [Fintype V] [Fintype I] (Y F : SimpleGraph V) (sub : F≤Y)
variable (site : I→V) (light : Finset I) (owner : I→P)

def RimSites (c : F.ConnectedComponent) := {i : I // i∈light ∧ site i∈c.supp}
instance rimSitesFinite (c : F.ConnectedComponent) : Fintype (RimSites F site light c) :=
  inferInstanceAs (Fintype {i : I // i∈light ∧ site i∈c.supp})

def componentEdge (c : F.ConnectedComponent) : c.toSimpleGraph.edgeSet ↪ Y.edgeSet where
  toFun e := ⟨Sym2.map Subtype.val e.val,by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ a b => exact sub he⟩
  inj' _ _ eq := Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val eq))

def componentSpine (hf : F.IsAcyclic) (c : F.ConnectedComponent) : StationSpine (P:=P) where
  A := c.toSimpleGraph.edgeSet
  V := ↥c
  I := RimSites F site light c
  tree := ends c.toSimpleGraph
  root := ⟨c.nonempty_supp.choose,c.nonempty_supp.choose_spec⟩
  site i := ⟨site i.val,i.property.2⟩
  owner i := owner i.val
  connected := whole_ends _ c.connected_toSimpleGraph
  size := by
    have h := (hf.isTree_connectedComponent c).card_edgeFinset
    rw [c.toSimpleGraph.edgeFinset_card] at h
    exact h

def componentRim (hf : F.IsAcyclic) (c : F.ConnectedComponent) :
    EndpointEmbedding (componentSpine F site light owner hf c).skeleton (RigidApex.skeleton Y site) where
  edge := Function.Embedding.sumMap (componentEdge Y F sub c)
    (Function.Embedding.subtype (fun i : I => i∈light ∧ site i∈c.supp))
  vertex := Function.Embedding.optionMap (Function.Embedding.subtype (·∈c.supp))
  incidence e := by
    rcases e with a|i
    · have mapped := congrArg (Sym2.map (fun v : ↥c => v.val)) a.val.out_eq
      let b := componentEdge Y F sub c a
      have p : s((ends Y b).1,(ends Y b).2)=b.val := b.val.out_eq
      have q : SameEnds (onEnds (fun v : ↥c => v.val) (ends c.toSimpleGraph a)) (ends Y b) :=
        Sym2.mk_eq_mk_iff.mp (mapped.trans p.symm)
      rcases q with h|h
      · exact Or.inl (congrArg (onEnds some) h)
      · exact Or.inr (congrArg (onEnds some) h)
    · exact Or.inl rfl

omit [Fintype V] in
theorem component_edge_apart (c d : F.ConnectedComponent) (ne : c≠d)
    (a : c.toSimpleGraph.edgeSet) (b : d.toSimpleGraph.edgeSet) :
    componentEdge Y F sub c a ≠ componentEdge Y F sub d b := by
  intro eq
  have h := congrArg (fun e : Y.edgeSet => e.val) eq
  have inA : (ends c.toSimpleGraph a).1.val ∈ (componentEdge Y F sub c a).val :=
    Sym2.mem_map.mpr ⟨_,(a.val.out_eq ▸ Sym2.mem_mk_left _ _),rfl⟩
  rw [h] at inA
  obtain ⟨v,_,same⟩ := Sym2.mem_map.mp inA
  have hc := (ends c.toSimpleGraph a).1.property
  have hd := v.property
  change F.connectedComponentMk _=c at hc
  change F.connectedComponentMk _=d at hd
  exact ne (hc.symm.trans ((congrArg F.connectedComponentMk same).symm.trans hd))

end DistinctCycleLengths.Structure
