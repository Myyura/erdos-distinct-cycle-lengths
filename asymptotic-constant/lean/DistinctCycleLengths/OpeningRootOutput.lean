module
public import DistinctCycleLengths.OpeningRecursiveState

/-! Finalizing the remaining open piece at the root produces actual
connected rows. Empty station sets are discarded and have zero credit. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees NetworkBudget NetworkRoster Stations
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}

omit [Fintype V] [DecidableEq V] in
theorem transfer_group {N : V→Network} (S : StationSpine (P:=V)) (H : Network)
    (T : CycleTransfer (S.asNetwork N) H.graph) (e) :
    (S.labelsTransfer N H T).group e=T.group ((S.labels N).iso.edge.symm e) := by
  classical
  simp only [StationSpine.labelsTransfer,CycleTransfer.trans,OpenTransfer.close,EndpointEmbedding.openTransfer,
    EndpointIso.embedding,EndpointIso.trans,EndpointIso.symm,StationSpine.networkIso]
  ext b; simp

namespace Pieces
variable (p : Pieces Q x)
def Kept := {j : Option p.rows // Nonempty (p.spine j).I}
instance : Fintype p.Kept := inferInstanceAs (Fintype {j : Option p.rows // Nonempty (p.spine j).I})
def keptIndex := (Fintype.equivFin p.Kept).symm
def resultSpine (i : Fin (Fintype.card p.Kept)) := p.spine (p.keptIndex i).val
theorem inhabited (i) : Nonempty (p.resultSpine i).I := (p.keptIndex i).property
def resultTransfer (i) := (p.resultSpine i).labelsTransfer Q.nets (Q.nets x) (p.circuit (p.keptIndex i).val)
def resultOwner (i) (j : Fin ((p.resultSpine i).labels Q.nets).row.stationCount) : p.Slot :=
  ⟨(p.keptIndex i).val,((p.resultSpine i).labels Q.nets).index j⟩

variable {U scale : ℕ}
def output (S : State Q U scale x) : RowOpening (networkGraph (Q.nets x)) where
  rows := Fintype.card S.toPieces.Kept
  edges i := ((S.toPieces.resultSpine i).labels Q.nets).m
  verts i := ((S.toPieces.resultSpine i).labels Q.nets).n
  graph i := ((S.toPieces.resultSpine i).labels Q.nets).graph
  decoration i := .stations ((S.toPieces.resultSpine i).labels Q.nets).row
  connected i := by
    let := S.toPieces.inhabited i
    exact (cut_iff_vertex _ _).mpr (by simpa [Whole] using (S.toPieces.resultSpine i).labels_connected Q.nets)
  group i := (S.toPieces.resultTransfer i).group
  nonempty i := (S.toPieces.resultTransfer i).nonempty
  separate := by
    rintro ⟨i,e⟩ ⟨j,f⟩ ne
    by_cases eq : i=j
    · subst j; exact (S.toPieces.resultTransfer i).disjoint e f (fun h => ne (congrArg (Sigma.mk i) h))
    · have diff : (S.toPieces.keptIndex i).val≠(S.toPieces.keptIndex j).val :=
        fun h => eq (S.toPieces.keptIndex.injective (Subtype.ext h))
      simpa only [resultTransfer,transfer_group] using S.separate _ _ diff
        (((S.toPieces.resultSpine i).labels Q.nets).iso.edge.symm e) (((S.toPieces.resultSpine j).labels Q.nets).iso.edge.symm f)
  cycles i c hc := by
    apply (mem_cycles_iff _ _).mpr
    apply circuit_iff.mp
    have q := (S.toPieces.resultTransfer i).circuits c (circuit_iff.mpr ((mem_cycles_iff _ _).mp hc))
    convert q using 1
    ext; simp

def slots (S : State Q U scale x) : (output S).Entry ↪ S.toPieces.Slot where
  toFun a := S.toPieces.resultOwner a.1 a.2
  inj' := by
    rintro ⟨i,e⟩ ⟨j,f⟩ eq
    have ij := congrArg Sigma.fst eq
    obtain rfl : i=j := S.toPieces.keptIndex.injective (Subtype.ext ij)
    have h : ((S.toPieces.resultSpine i).labels Q.nets).index e=((S.toPieces.resultSpine i).labels Q.nets).index f := by
      change Sigma.mk (β:=fun j => (S.toPieces.spine j).I) _ _ = Sigma.mk _ _ at eq
      exact (Sigma.mk.inj_iff.mp eq).2 |> eq_of_heq
    exact congrArg (Sigma.mk i) (((S.toPieces.resultSpine i).labels Q.nets).index.injective h)

theorem entry_rank (S : State Q U scale x) (a : (output S).Entry) :
    (output S).entryValue a=(Q.nets (S.toPieces.owner (slots S a))).rank := by
  obtain ⟨i,j⟩ := a
  let P := S.toPieces.resultSpine i
  change (P.labels Q.nets).row.stationRank j=(Q.nets (P.owner ((P.labels Q.nets).index j))).rank
  rw [LabelledTree.station_rank]
  simp [Network.rank,External,add_comm]

def contribution (p : Pieces Q x) (j : Option p.rows) := (p.spine j).credit Q.nets-1

theorem result_rank (S : State Q U scale x) : (output S).rowRank+1≥S.toPieces.credit := by
  let p := S.toPieces
  have rank (i) : ((p.resultSpine i).labels Q.nets).m+1-((p.resultSpine i).labels Q.nets).n=
      p.contribution (p.keptIndex i).val := by
    let := p.inhabited i
    have h := (p.resultSpine i).labels_rank Q.nets
    change _ = (p.resultSpine i).credit Q.nets-1
    omega
  have total : (output S).rowRank=∑ j : p.Kept,p.contribution j.val := by
    change (∑i,(((p.resultSpine i).labels Q.nets).m+1-((p.resultSpine i).labels Q.nets).n))=_
    simp_rw [rank]
    exact p.keptIndex.sum_comp (fun j => p.contribution j.val)
  have all : (∑ j : p.Kept,p.contribution j.val)=∑ j,p.contribution j := by
    let h (j : Option p.rows) := Nonempty (p.spine j).I
    change (∑ j : {j // h j},p.contribution j.val)=_
    rw [←Finset.sum_subtype (univ.filter h) (by simp) (fun j => p.contribution j)]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have none : IsEmpty (p.spine j).I := not_nonempty_iff.mp (fun a => hj (mem_filter.mpr ⟨mem_univ _,a⟩))
    let := none
    simp [contribution,StationSpine.credit]
  rw [total,all,Fintype.sum_option]
  change (∑ j,((p.spine (some j)).credit Q.nets-1))+(p.spine none).credit Q.nets≤_
  unfold contribution
  omega

end Pieces
end DistinctCycleLengths.Structure.NetworkRecursion
end
