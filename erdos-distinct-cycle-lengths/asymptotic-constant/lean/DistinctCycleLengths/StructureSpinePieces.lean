module
public import DistinctCycleLengths.StructureSpineTerminals
public import DistinctCycleLengths.StructureNetworkOpening
public import DistinctCycleLengths.StructureOpeningRank

/-! A completed piece of the rooted reconstruction projects its output
cycles to real source cycles. Finalizing an open rooted piece simply
forgets the unused terminal-path data. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.EarCount Stations NetworkBudget
open scoped Classical
variable {E V F X H Z : Type*}
structure CycleTransfer (g : E→V×V) (h : F→X×X) where
  group : E→Finset F
  nonempty : ∀e,(group e).Nonempty
  disjoint : ∀e f,e≠f→Disjoint (group e) (group f)
  circuits : ∀s,Circuit g s→Circuit h (s.biUnion group)

variable {g : E→V×V} {h : F→X×X} {k : H→Z×Z}
def OpenTransfer.close {u v : V} {x y : X} (T : OpenTransfer g u v h x y) : CycleTransfer g h :=
  ⟨T.group,T.nonempty,T.disjoint,T.circuits⟩

def CycleTransfer.trans (T : CycleTransfer g h) (R : CycleTransfer h k) : CycleTransfer g k where
  group e := (T.group e).biUnion R.group
  nonempty e := by
    obtain ⟨a,ha⟩ := T.nonempty e
    obtain ⟨b,hb⟩ := R.nonempty a
    exact ⟨b,mem_biUnion.mpr ⟨a,ha,hb⟩⟩
  disjoint e f ne := by
    apply disjoint_left.mpr
    intro b l r
    obtain ⟨i,hi,ib⟩ := mem_biUnion.mp l
    obtain ⟨j,hj,jb⟩ := mem_biUnion.mp r
    by_cases eq : i=j
    · exact disjoint_left.mp (T.disjoint _ _ ne) hi (eq.symm ▸ hj)
    · exact disjoint_left.mp (R.disjoint _ _ eq) ib jb
  circuits s cs := by simpa only [biUnion_biUnion] using R.circuits _ (T.circuits s cs)

variable {P : Type} (N : P→Network)
namespace StationSpine
variable (S : StationSpine (P:=P))
def credit : ℕ := ∑ i : S.I,((N (S.owner i)).rank+1)

theorem labels_rank [Nonempty S.I] : (S.labels N).m+1-(S.labels N).n+1 = S.credit N := by
  let l := S.labels N
  have cv : l.row.stationCount=Fintype.card S.I := by simpa using Fintype.card_congr l.index
  have c0 := Fintype.card_pos (α:=S.I)
  have rk := l.row.rank_eq (by omega)
  have per (j) : l.row.stationRank j=(N (S.owner (l.index j))).rank := by
    rw [l.station_rank]
    simp [Network.rank,External,add_comm]
  simp_rw [per] at rk
  rw [l.index.sum_comp (fun i => (N (S.owner i)).rank)] at rk
  simp only [credit,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  change l.m+1-l.n+1 = (∑ i : S.I,(N (S.owner i)).rank)+Fintype.card S.I
  rw [cv] at rk
  omega

def labelsTransfer (K : Network) (T : CycleTransfer (S.asNetwork N) K.graph) :
    CycleTransfer (S.labels N).graph (networkGraph K) := by
  let l := S.labels N
  let iso := l.iso.symm.trans (S.networkIso N)
  let j := Fintype.equivFin (External (Fin K.insideCount))
  let out : EndpointIso K.graph (networkGraph K) := ⟨Equiv.refl _,j,fun e => (labelled_apply (Equiv.refl _) j _ e).symm⟩
  let u := l.iso.vertex (.inl none)
  exact ((iso.embedding.openTransfer u u).close.trans T).trans ((out.embedding.openTransfer (.inl true) (.inl true)).close)

theorem labels_connected [Nonempty S.I] : Whole (S.labels N).graph :=
  (S.labels N).iso.whole (whole_collapsed S.tree S.site (S.station N) S.connected (fun i => (N (S.owner i)).connected))

end StationSpine
end DistinctCycleLengths.Structure
