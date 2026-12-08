module

public import DistinctCycleLengths.RigidApex
public import DistinctCycleLengths.TwoTrees
public import DistinctCycleLengths.MeshSubdivisionBlock

/-! # Two-terminal network expansion and rigid-apex pruning

An edge carries a finite two-terminal multigraph with disjoint private vertices.
The pruned graph consists of subdivided spanning-tree edges and the original spoke
networks attached to a separate apex.
-/

@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open DistinctCycleLengths.TwoTrees
open DistinctCycleLengths.Mesh.Subdivision

variable {V : Type*} {I : Type*}

def Whole {A X : Type*} (g : A → X × X) :=
  VertexConnected g (fun _ => True) (fun _ => True)

def ends (G : SimpleGraph V) (e : G.edgeSet) : V × V := e.val.out

private theorem ends_spec (G : SimpleGraph V) (e : G.edgeSet) :
    s((ends G e).1,(ends G e).2) = e.val := e.val.out_eq

theorem whole_ends (G : SimpleGraph V) (h : G.Connected) : Whole (ends G) := by
  refine ⟨⟨h.nonempty.some,trivial⟩,?_⟩
  intro c eq x _ y _
  have adj {u w} (hw : G.Adj u w) : c u = c w := by
    let e : G.edgeSet := ⟨s(u,w), hw⟩
    obtain ⟨hu,hv⟩ | ⟨hu,hv⟩ := Sym2.eq_iff.mp (ends_spec G e)
    · simpa [hu,hv] using eq e trivial trivial trivial
    · simpa [hu,hv] using (eq e trivial trivial trivial).symm
  obtain ⟨p⟩ := h x y
  induction p with
  | nil => rfl
  | cons edge _ ih => exact (adj edge).trans ih

/-- The edge labels are all nonspokes of the apex-deleted graph and the individual spokes. -/
abbrev Labels (Y : SimpleGraph V) (I : Type*) := Y.edgeSet ⊕ I

def skeleton (Y : SimpleGraph V) (site : I → V) : Labels Y I → Option V × Option V
  | .inl e => onEnds some (ends Y e)
  | .inr i => (some (site i),none)

def port {X J : Type*} {W : J → Type*} (g : J → X × X) (j : J) :
    External (W j) → X ⊕ Private W
  | .inl false => .inl (g j).1
  | .inl true => .inl (g j).2
  | .inr w => .inr ⟨j,w⟩

def expand {X J : Type*} {B W : J → Type*} (g : J → X × X)
    (N : (j : J) → B j → External (W j) × External (W j)) :
    Private B → (X ⊕ Private W) × (X ⊕ Private W) :=
  fun ⟨j,b⟩ => onEnds (port g j) (N j b)

theorem skeleton_connected (Y : SimpleGraph V) (site : I → V) [Nonempty I]
    (hY : Y.Connected) : Whole (skeleton Y site) := by
  classical
  refine ⟨⟨none,trivial⟩,?_⟩
  intro c align
  let i : I := Classical.choice inferInstance
  have spine (v : V) : c (some v) = c none :=
    ((whole_ends Y hY).2 (fun z => c (some z))
      (fun e _ _ _ => align (.inl e) trivial trivial trivial)
      v trivial (site i) trivial).trans (align (.inr i) trivial trivial trivial)
  intro u _ v _
  cases u <;> cases v <;> simp [spine]

theorem expand_connected {X J : Type*} {B W : J → Type*} (g : J → X × X)
    (N : (j : J) → B j → External (W j) × External (W j))
    (hg : Whole g) (hN : ∀ j, Whole (N j)) : Whole (expand g N) := by
  obtain ⟨⟨x,_⟩,base⟩ := hg
  refine ⟨⟨.inl x,trivial⟩,?_⟩
  intro c align
  have fiber (j) (p q : External (W j)) :
      c (port g j p) = c (port g j q) :=
    (hN j).2 (c ∘ port g j) (fun e _ _ _ => align ⟨j,e⟩ trivial trivial trivial)
      p trivial q trivial
  have core (v w) : c (.inl v) = c (.inl w) :=
    base (c ∘ Sum.inl) (fun e _ _ _ => fiber e (.inl false) (.inl true)) v trivial w trivial
  have anchor (z : X ⊕ Private W) : c z = c (.inl x) := by
    rcases z with v|⟨j,w⟩
    · exact core v x
    · exact (fiber j (.inr w) (.inl false)).trans (core _ _)
  exact fun u _ v _ => (anchor u).trans (anchor v).symm

/-- Connected Euler rank, using the actual vertex and edge types of a labelled graph. -/
def labelledRank {A X : Type*} [Fintype A] [Fintype X] (_ : A → X × X) : ℤ :=
  (Fintype.card A : ℤ) - Fintype.card X + 1

theorem rank_expansion {J X : Type*} [Fintype J] [Fintype X] {B W : J → Type*}
    [∀ j, Fintype (B j)] [∀ j, Fintype (W j)] (g : J → X × X)
    (N : (j : J) → B j → External (W j) × External (W j)) :
    labelledRank (expand g N) = labelledRank g + ∑ j, labelledRank (N j) := by
  simp [labelledRank, Private, External, Fintype.card_sigma, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

variable (Y : SimpleGraph V) (T : SimpleGraph V) (site : I → V)
variable {B W : Labels Y I → Type*}
variable (N : (j : Labels Y I) → B j → External (W j) × External (W j))

abbrev Spokes (D : Labels Y I → Type*) := fun i : I => D (.inr i)

/-- The output has the subdivided tree as its spine, and precisely the original spoke networks. -/
def pruned (d : T.edgeSet → ℕ) :=
  collapsed (segments (ends T) d) (fun i => Sum.inl (site i) : I → Node V d)
    (fun i => N (.inr i))

theorem pruned_connected [Nonempty I] (hT : T.IsTree) (d : T.edgeSet → ℕ)
    (hN : ∀ e, Whole (N e)) : Whole (pruned Y T site N d) := by
  classical
  let g := segments (ends T) d
  have hg : Whole g := full_subdivision _ _ (whole_ends T hT.connected)
  refine ⟨⟨.inl none,trivial⟩,?_⟩
  intro c align
  have fiber (i : I) (p q : External (W (.inr i))) :
      c (outPort (fun i => (Sum.inl (site i) : Node V d)) i p) =
      c (outPort (fun i => (Sum.inl (site i) : Node V d)) i q) :=
    (hN (.inr i)).2 (fun p => c (outPort (fun k => (Sum.inl (site k) : Node V d)) i p)) (fun b _ _ _ => align (.inr ⟨i,b⟩) trivial trivial trivial)
      p trivial q trivial
  let i : I := Classical.choice inferInstance
  have spine (z : Node V d) : c (.inl (some z)) = c (.inl none) :=
    (hg.2 (fun v => c (.inl (some v))) (fun e _ _ _ => align (.inl e) trivial trivial trivial)
      z trivial (.inl (site i)) trivial).trans (fiber i (.inl false) (.inl true))
  have anchor (z) : c z = c (.inl none) := by
    rcases z with (_|z)|⟨j,w⟩
    · rfl
    · exact spine z
    · exact fiber j (.inr w) (.inl true)
  exact fun u _ v _ => (anchor u).trans (anchor v).symm

variable [Fintype V] [Fintype I] [DecidableRel Y.Adj] [DecidableRel T.Adj]
variable [∀ j, Fintype (B j)] [∀ j, Fintype (W j)]

omit [DecidableRel Y.Adj] in
theorem rank_pruned (hT : T.IsTree) (d : T.edgeSet → ℕ) :
    labelledRank (pruned Y T site N d) =
      (Fintype.card I : ℤ) - 1 + ∑ i, labelledRank (N (.inr i)) := by
  have ht := hT.card_edgeFinset
  rw [T.edgeFinset_card] at ht
  simp at ht
  simp [labelledRank, OutE,OutV,Node,Seg,External,Private, Fintype.card_sigma,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  omega

/-- Pruning costs exactly the rank of the apex-deleted skeleton plus the original network
ranks of every nonspoke; arbitrary positive choices of tree path lengths are allowed. -/
theorem network_rank_loss (hT : T.IsTree) (d : T.edgeSet → ℕ) :
    labelledRank (expand (skeleton Y site) N) - labelledRank (pruned Y T site N d) =
      rank Y + ∑ e : Y.edgeSet, labelledRank (N (.inl e)) := by
  rw [rank_expansion, rank_pruned Y T site N hT]
  simp [labelledRank,rank,Labels,Fintype.sum_sum_type, Y.edgeFinset_card]
  ring

end DistinctCycleLengths.RigidApex
