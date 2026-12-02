module
public import DistinctCycleLengths.StructureParallelPresentation

/-! Rerooting at a heavy parallel class. All old class members keep
their original child rank. The new complementary branch has rank equal
to the original rank minus one minus the entire class rank. -/
@[expose] public section
namespace DistinctCycleLengths.Structure.ParallelClass
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] {g : I→V×V} (P : ParallelClass g)
variable {B W : I→Type} (N : (i:I)→B i→External (W i)×External (W i))

def folded := composeNetworks P.base (fun j => N (P.asExpansion.edge j))
def foldedIso : EndpointIso (expand P.poles (P.folded N)) (expand g N) :=
  EndpointIso.trans (⟨regroupEdges,regroupVertices,expanded_composition P.poles P.base _⟩ : EndpointIso _ _) (P.asExpansion.expand N)

variable [∀i,Fintype (B i)] [∀i,Fintype (W i)]
def classRank := (P.labels.card:ℤ)-1+∑e∈P.labels,labelledRank (N e)

theorem some_rank (e : ↥P.labels) : labelledRank (P.folded N (some e))=labelledRank (N e.val) := by
  apply (composed_rank P.base (fun j => N (P.asExpansion.edge j)) (some e)).trans
  change labelledRank unitNetwork+(∑ _ : PUnit,labelledRank (N e.val))=_
  simp [labelledRank,External]

theorem complement_rank : labelledRank (P.folded N none)+P.classRank N=labelledRank (expand g N)-1 := by
  have total := (P.foldedIso N).rank_eq
  rw [rank_expansion,Fintype.sum_option] at total
  simp_rw [P.some_rank N] at total
  rw [sum_coe_sort P.labels (fun i => labelledRank (N i))] at total
  have base : labelledRank P.poles=(P.labels.card:ℤ) := by simp [labelledRank,Branch];ring
  rw [base] at total
  unfold classRank
  linarith only [total]

variable {m n : ℕ} {G : Edges m n}

def balancedPresentation (iso : EndpointIso (expand g N) G) (bi : BiconnectedOn g univ univ)
    (nl : ∀i,(g i).1≠(g i).2) (third : ∃v,v≠P.a∧v≠P.b)
    (wn : ∀i,Whole (N i)) (bc : ∀i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
    (ln : ∀i e,(N i e).1≠(N i e).2) (half : ∀i,2*labelledRank (N i)≤labelledRank G-1)
    (heavy : labelledRank G-1≤2*P.classRank N) : ParallelPresentation G where
  J := P.Branch
  B := deepEdges (fun j => B (P.asExpansion.edge j))
  W := deepPrivate P.priv (fun j => W (P.asExpansion.edge j))
  poles := P.poles
  polesNe := P.poles_differ
  net := P.folded N
  iso := (P.foldedIso N).trans iso
  whole i := composed_whole P.base (fun j => N (P.asExpansion.edge j)) i (P.networks_whole bi third i) (fun _ => wn _)
  closed i := composed_closed P.base (fun j => N (P.asExpansion.edge j)) i (P.networks_loopless nl i)
    (P.networks_whole bi third i) (P.networks_closed bi i) (fun _ => wn _) (fun _ => bc _)
  noloop := by
    rintro i ⟨j,e⟩ eq
    apply ln (P.asExpansion.edge ⟨i,j⟩) e
    apply port_injective (P.base i) j (P.networks_loopless nl i j)
    exact (innerVertex i).injective eq
  balanced := by
    rintro (_|i)
    · have rhs := P.complement_rank N
      rw [iso.rank_eq] at rhs
      omega
    · rw [P.some_rank N]; exact half i.val

end
end DistinctCycleLengths.Structure.ParallelClass
