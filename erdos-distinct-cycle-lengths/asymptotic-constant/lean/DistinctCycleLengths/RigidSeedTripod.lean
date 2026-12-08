module
public import DistinctCycleLengths.RigidBGArc

/-! A tree joining three prescribed vertices in a connected graph. One arm
may have length zero if its terminal is the common branch vertex. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} {G : SimpleGraph X}

abbrev SeedArm := Option Bool

def armChoice {Y : Type*} (a b c : Y) : SeedArm → Y
  | none => a
  | some false => b
  | some true => c

structure Tripod (G : SimpleGraph X) (terminal : SeedArm → X) where
  center : X
  arm : ∀ i,G.Walk (terminal i) center
  path : ∀ i,(arm i).IsPath
  meet : ∀ i j,i≠j → ∀ z,z∈(arm i).support → z∈(arm j).support → z=center

theorem tripod_from_path (conn : G.Connected) (a : X) {b c : X} (w : G.Walk b c) (wl : w.IsPath) :
    ∃ T : Tripod G (armChoice a b c),∀ e∈w.edges,∃ i,e∈(T.arm i).edges := by
  classical
  let B : Set X := {z | z∈w.support}
  obtain ⟨x,hx,o,ho,q,hq,hmeet⟩ := between_sets_path G conn {a} B
    ⟨a,rfl⟩ ⟨b,w.start_mem_support⟩
  have xa : x=a := hx
  subst x
  change o∈w.support at ho
  let l := w.takeUntil o ho
  let r := w.dropUntil o ho
  have cut : l.append r=w := w.take_spec ho
  have lr (z) (hl : z∈l.support) (hr : z∈r.reverse.support) : z=o := by
    by_contra ne
    have both : (l.append r).IsPath := cut ▸ wl
    exact both.ne_of_mem_support_of_append ne hl (by simpa using hr) rfl
  have ql (z) (jq : z∈q.support) (jl : z∈l.support) : z=o :=
    (hmeet z jq).2 (w.support_takeUntil_subset_support ho jl)
  have qr (z) (jq : z∈q.support) (jr : z∈r.reverse.support) : z=o :=
    (hmeet z jq).2 (w.support_dropUntil_subset_support ho (by simpa using jr))
  let arms : (i : SeedArm) → G.Walk (armChoice a b c i) o
    | none => q
    | some false => l
    | some true => r.reverse
  refine ⟨⟨o,arms,?_,?_⟩,?_⟩
  · rintro (_|(_|_))
    · exact hq
    · exact wl.takeUntil ho
    · exact (wl.dropUntil ho).reverse
  · rintro (_|(_|_)) (_|(_|_)) ne z h k
    all_goals first | exact (ne rfl).elim | exact ql z h k | exact ql z k h |
      exact qr z h k | exact qr z k h | exact lr z h k | exact lr z k h
  · intro e he
    rw [←cut,Walk.edges_append,List.mem_append] at he
    rcases he with h|h
    · exact ⟨some false,h⟩
    · exact ⟨some true,by change e∈r.reverse.edges;simpa using h⟩

theorem exists_tripod (conn : G.Connected) (a b c : X) : Nonempty (Tripod G (armChoice a b c)) := by
  let p := (conn b c).some.toPath
  exact ⟨(tripod_from_path conn a p.val p.property).choose⟩


structure MarkedTripod (F : Skeleton) (mark : F.Edge) where
  pole : Fin F.n
  feet : SeedArm ↪ Off pole
  adjacent : ∀ i,F.graph.Adj pole (feet i).val
  marked : s(pole,(feet none).val)=mark.val
  tree : Tripod (F.graph.induce (Off pole)) feet

theorem exists_marked_tripod (F : Skeleton) (mark : F.Edge) : Nonempty (MarkedTripod F mark) := by
  classical
  let u := mark.val.out.1
  let v := mark.val.out.2
  have eq : s(u,v)=mark.val := mark.val.out_eq
  have av := F.graph.mem_edgeSet.mp (eq.symm ▸ mark.property)
  let N := (F.graph.neighborFinset u).erase v
  have ncard : 1<N.card := by
    rw [card_erase_of_mem ((F.graph.mem_neighborFinset ..).mpr av),F.graph.card_neighborFinset_eq_degree]
    have := degree_lower F.graph F.rigid u
    omega
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp ncard
  obtain ⟨bv,hb⟩ := mem_erase.mp hb
  obtain ⟨cv,hc⟩ := mem_erase.mp hc
  have ab := (F.graph.mem_neighborFinset ..).mp hb
  have ac := (F.graph.mem_neighborFinset ..).mp hc
  let a' : Off u := ⟨v,av.ne.symm⟩
  let b' : Off u := ⟨b,ab.ne.symm⟩
  let c' : Off u := ⟨c,ac.ne.symm⟩
  let feet : SeedArm ↪ Off u := ⟨armChoice a' b' c',by
    rintro (_|(_|_)) (_|(_|_)) h
    all_goals first | rfl | exact (bv (congrArg Subtype.val h)).elim |
      exact (cv (congrArg Subtype.val h)).elim | exact (bc (congrArg Subtype.val h)).elim |
      exact (bv (congrArg Subtype.val h.symm)).elim | exact (cv (congrArg Subtype.val h.symm)).elim |
      exact (bc (congrArg Subtype.val h.symm)).elim⟩
  have conn := connected _ (by decide : 0<2) (vertexConnectivity_delete F.graph F.rigid u)
  obtain ⟨tree⟩ := exists_tripod conn a' b' c'
  refine ⟨⟨u,feet,?_,eq,tree⟩⟩
  rintro (_|(_|_)) <;> first | exact av | exact ab | exact ac

end DistinctCycleLengths.RigidApex
