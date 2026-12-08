module
public import DistinctCycleLengths.StationPacketPieces
public import DistinctCycleLengths.StationPackets

/-! Ordinary station groups and separated singletons in an actual tree row.
Their pieces retain original edge labels and lose only the Euler ranks
charged to separating the groups. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Cutoff
open scoped Classical

private theorem light_covered {V I : Type*} {T : SimpleGraph V} {ht : T.IsTree} {site : I→V}
    {w : I→ℕ} {s : Finset I} {k} (plan : PacketPlan T ht site w s k) {i} (hi : i∈s) :
    ∃ g∈plan.groups,i∈g := mem_biUnion.mp (plan.cover.symm ▸ hi)

variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)
variable (w : Fin r.stationCount → ℕ) (light : Finset (Fin r.stationCount)) (k : ℕ)

structure MixedPlan where
  groups : Finset (Finset (Fin r.stationCount))
  cover : groups.biUnion id=univ
  member : ∀ s∈groups,s.Nonempty ∧ ((s⊆light ∧ ∑ i∈s,w i ≤ k) ∨ ∃ i∉light,s={i})
  separated : ∀ s∈groups,∀ t∈groups,s≠t → Disjoint s t ∧ Disjoint (r.packetEdges s) (r.packetEdges t)
  charge : (groups.card-1)*k ≤ 3*(∑ i∈light,w i) + k*(univ\light).card

theorem TreeRow.singleton_hull (i : Fin r.stationCount) :
    hull r.simpleTree r.isTree r.site {i} = ∅ := by
  let p : r.simpleTree.Walk (r.site i) (r.site i) := .nil
  have eq : route r.simpleTree r.isTree (r.site i) (r.site i)=p :=
    congrArg Subtype.val ((r.isTree.isAcyclic.subsingleton_path _ _).elim ⟨_,route_spec r.simpleTree r.isTree _ _⟩ ⟨p,by simp [p]⟩)
  simp [hull,eq,p]

theorem grouped_stations (small : ∀ i∈light,3*w i≤k) : Nonempty (MixedPlan r w light k) := by
  classical
  have pkg : Nonempty (PacketPlan r.simpleTree r.isTree r.site w light k) := by
    rcases light.eq_empty_or_nonempty with empty|ne
    · exact ⟨⟨∅,by simp [empty],by simp,by simp⟩⟩
    · exact packets _ _ _ _ _ _ ne small
  obtain ⟨P⟩ := pkg
  let heavy := univ\light
  let S := heavy.image (fun i => ({i}:Finset (Fin r.stationCount)))
  have singles (s : Finset (Fin r.stationCount)) : s∈S ↔ ∃ i∉light,s={i} := by
    simp [S,heavy,eq_comm]
  have singleGroups (s) (mem : s∈S) : s.Nonempty := by
    obtain ⟨i,_,rfl⟩ := (singles s).mp mem
    simp
  have cover : (P.groups∪S).biUnion id=univ := by
    ext i
    constructor
    · exact fun _ => mem_univ _
    · intro _
      by_cases hi : i∈light
      · obtain ⟨s,ps,is⟩ := light_covered P hi
        exact mem_biUnion.mpr ⟨s,mem_union_left _ ps,is⟩
      · exact mem_biUnion.mpr ⟨{i},mem_union_right _ ((singles _).mpr ⟨i,hi,rfl⟩),mem_singleton_self _⟩
  refine ⟨⟨P.groups∪S,cover,?_,?_,?_⟩⟩
  · intro s hs
    rcases mem_union.mp hs with a|b
    · have facts := P.member s a
      exact ⟨facts.1,Or.inl ⟨facts.2.1,facts.2.2.1⟩⟩
    · exact ⟨singleGroups s b,Or.inr ((singles s).mp b)⟩
  · intro s hs t ht ne
    have cross {s t} (ps : s∈P.groups) (ts : t∈S) :
        Disjoint s t ∧ Disjoint (r.packetEdges s) (r.packetEdges t) := by
      obtain ⟨j,hj,rfl⟩ := (singles t).mp ts
      have dis : Disjoint s {j} := by simpa using (fun h => hj ((P.member _ ps).2.1 h) : j∉s)
      exact ⟨dis,r.packet_disjoint dis (by rw [r.singleton_hull]; simp)⟩
    rcases mem_union.mp hs with ps|ss <;> rcases mem_union.mp ht with pt|st
    · have both := P.separated s ps t pt ne
      exact ⟨both.1,r.packet_disjoint both.1 both.2⟩
    · exact cross ps st
    · exact ⟨(cross pt ss).1.symm,(cross pt ss).2.symm⟩
    · obtain ⟨i,_,rfl⟩ := (singles s).mp ss
      obtain ⟨j,_,rfl⟩ := (singles t).mp st
      have ij : i≠j := fun h => ne (h ▸ rfl)
      have dis : Disjoint ({i}:Finset _) {j} := by simpa using ij
      exact ⟨dis,r.packet_disjoint dis (by rw [r.singleton_hull]; simp)⟩
  · have size : (P.groups∪S).card ≤ P.groups.card+heavy.card := (card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)
    have sub : (P.groups∪S).card-1 ≤ (P.groups.card-1)+heavy.card := by omega
    have first := Nat.mul_le_mul_right k sub
    rw [Nat.add_mul] at first
    exact first.trans (by rw [Nat.mul_comm heavy.card k]; exact Nat.add_le_add_right (P.group_charge ..) _)

namespace MixedPlan
variable {r w light k} (p : MixedPlan r w light k)

def pieces : Finset (Mesh.Cutoff.Piece G) := p.groups.biUnion r.pieces

theorem owner {q : Mesh.Cutoff.Piece G} (hq : q∈p.pieces) :
    ∃ s∈p.groups,q∈r.pieces s ∧ edges G q⊆r.packetEdges s := by
  obtain ⟨s,hs,hq⟩ := mem_biUnion.mp hq
  exact ⟨s,hs,hq,(r.pieces_spec _ (p.member _ hs).1).2.1 _ hq⟩

private theorem disjoint_pieces {s t} (ps : s∈p.groups) (pt : t∈p.groups) (ne : s≠t) :
    Disjoint (r.pieces s) (r.pieces t) := by
  apply disjoint_left.mpr
  intro q qs qt
  obtain ⟨e,he⟩ := q.property.1
  exact disjoint_left.mp (p.separated _ ps _ pt ne).2
    ((r.pieces_spec _ (p.member _ ps).1).2.1 _ qs he) ((r.pieces_spec _ (p.member _ pt).1).2.1 _ qt he)

theorem unique_owner {q : Mesh.Cutoff.Piece G} {s t} (ps : s∈p.groups) (pt : t∈p.groups)
    (qs : q∈r.pieces s) (qt : q∈r.pieces t) : s=t :=
  by_contra (fun h => disjoint_left.mp (p.disjoint_pieces ps pt h) qs qt)

theorem edge_separate : Separate G p.pieces := by
  intro q hq z hz ne
  obtain ⟨s,ps,qs,subq⟩ := p.owner hq
  obtain ⟨t,pt,zt,subz⟩ := p.owner hz
  by_cases same : s=t
  · subst t; exact (r.pieces_spec _ (p.member _ ps).1).1 q qs z zt ne
  · exact (p.separated _ ps _ pt same).2.mono subq subz

theorem euler_loss (many : 1≤r.stationCount) :
    (m+1-n) ≤ (∑ q∈p.pieces,pieceRank G q) + (p.groups.card-1) := by
  have dis {s t} (hs : s∈p.groups) (ht : t∈p.groups) (ne : s≠t) := (p.separated _ hs _ ht ne).1
  have rank := sum_le_sum (s:=p.groups) (fun s hs => (r.pieces_spec s (p.member s hs).1).2.2)
  rw [sum_add_distrib,← sum_biUnion (fun s hs t ht h => p.disjoint_pieces hs ht h)] at rank
  have ranks : (∑ s∈p.groups,∑ i∈s,r.stationRank i) = ∑ i,r.stationRank i := by
    exact (sum_biUnion (s:=p.groups) (t:=id) (f:=r.stationRank) (fun _ hs _ ht h => dis hs ht h)).symm.trans
      (congrArg (fun g : Finset (Fin r.stationCount) => ∑ i∈g,r.stationRank i) p.cover)
  have groupsize : ∑ s∈p.groups,s.card = r.stationCount := by
    exact (card_biUnion (s:=p.groups) (t:=id) (fun _ hs _ ht h => dis hs ht h)).symm.trans
      ((congrArg card p.cover).trans (by simp))
  have add : ∑ s∈p.groups,s.card = (∑ s∈p.groups,(s.card-1)) + p.groups.card := by
    calc
      _ = ∑ s∈p.groups,((s.card-1)+1) := sum_congr rfl (fun s hs => by
        have pos := card_pos.mpr (p.member s hs).1; omega)
      _ = _ := by simp [sum_add_distrib]
  have positive : 0<p.groups.card := by
    by_contra! zero
    have empty := card_eq_zero.mp (Nat.le_zero.mp zero)
    have cover := p.cover
    have eq := congrArg card cover
    simp [empty] at eq
    omega
  have eu := r.rank_eq many
  rw [ranks] at rank
  change _ ≤ (∑ q∈p.pieces,pieceRank G q) at rank
  omega

theorem rank_charge (many : 1≤r.stationCount) :
    ((m+1-n)-(∑ q∈p.pieces,pieceRank G q))*k ≤ 3*(∑ i∈light,w i)+k*(univ\light).card :=
  (Nat.mul_le_mul_right k (by have := p.euler_loss many; omega)).trans p.charge

end MixedPlan
end DistinctCycleLengths.Stations
