module
public import DistinctCycleLengths.RigidPairGrowth
public import DistinctCycleLengths.RigidSimpleSplit

/-! A simple BG ear increases the core excess by one, leaves both old
marks on old links, and supplies one entirely fresh core link. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F}

namespace Ear
variable (E : M.Ear)

theorem branch_src {a : M.verts} (loc : E.srcVertex=.inl a) : E.src=.inl a := by
  have recovered := E.recover_location E.src (Or.inl rfl)
  change E.pins.priorNode (.inl E.srcVertex)=E.src at recovered
  rw [loc] at recovered;exact recovered.symm

theorem branch_dst {b : M.verts} (loc : E.dstVertex=.inl b) : E.dst=.inl b := by
  have recovered := E.recover_location E.dst (Or.inr rfl)
  change E.pins.priorNode (.inl E.dstVertex)=E.dst at recovered
  rw [loc] at recovered;exact recovered.symm

theorem safe_at_internal {i : M.links} (pos : M.inLink (M.label i) E.src) : E.BranchSafe := by
  intro a _ loc;rw [E.branch_src loc] at pos;exact pos.elim

theorem safe_when_spanning (short : ∀ i,M.inner i=0) (full : Function.Surjective M.vertex) : E.BranchSafe := by
  have zero : E.arc.inner=0 := by
    by_contra! h
    let t : Fin E.arc.inner := ⟨0,by omega⟩
    exact E.arc.privateNode t (full (E.arc.vertex t.succ.castSucc))
  have endAr : (0 : Fin (E.arc.inner+1)).succ=Fin.last (E.arc.inner+1) := Fin.ext (by simp [zero])
  have unused := E.arc.newEdge 0
  rw [Fin.castSucc_zero,endAr,E.arc.first,E.arc.last] at unused
  intro a b la lb i eq;apply unused
  rw [E.branch_src la,E.branch_dst lb]
  refine ⟨⟨i,0⟩,?_⟩
  have edge := M.incidence (⟨i,0⟩ : Seg M.inner)
  have no : (0:Fin (M.inner i+1))=Fin.last (M.inner i) := Fin.ext (by simp [short i])
  have last : (segments M.graph M.inner (⟨i,0⟩ : Seg M.inner)).2=.inl (M.graph i).2 := by
    rw [no];simp [segments]
  dsimp only at edge
  rw [last] at edge
  exact edge.symm.trans (congrArg (Sym2.map (fun x : M.verts => M.vertex (.inl x))) eq.symm)

theorem old_segment (p : Seg M.inner) :
    ∃ q : Seg E.extended.inner,q.1≠none ∧ E.extended.edge q=M.edge p := by
  obtain ⟨⟨i,k⟩,eq⟩ := E.pins.priorEdge_bijective.2 p
  exact ⟨⟨some i,k⟩,Option.some_ne_none _,congrArg M.edge eq⟩

theorem new_link : E.extended.NewLink M none := by
  refine ⟨0,?_⟩
  rintro ⟨s,eq⟩;obtain ⟨q,ne,h⟩ := E.old_segment s
  exact ne (congrArg Sigma.fst (E.extended.edge.injective (h.trans eq)))

theorem preserve (triple : ThreeEdgeTheorem) (simple : E.extended.Simple) (p q : Seg M.inner)
    (prior : M.AmbientProperty (M.edge p) (M.edge q)) :
    E.extended.AmbientProperty (M.edge p) (M.edge q) := by
  obtain ⟨t,tn,sameP⟩ := E.old_segment p
  obtain ⟨u,un,sameQ⟩ := E.old_segment q
  rw [←sameP,←sameQ] at prior ⊢
  by_cases apart : E.extended.Separate t.1 u.1
  · by_contra bad
    have few := E.extended.failure_few _ _ bad
    have more := M.one_more E.extended triple simple E.old_edges t u apart few none (Ne.symm tn) (Ne.symm un) E.new_link
    have ord := E.excess
    unfold AmbientProperty at *;omega
  · exact E.extended.ambient_of_weak simple (E.extended.weak_meeting simple t u apart)

end Ear

theorem simple_start {M : LinkModel F} (simple : M.Simple) (proper : ¬Function.Surjective M.edge) :
    (∃ E : M.Ear,E.extended.Simple) ∨ ((∀ i,M.inner i=0) ∧ ¬Function.Surjective M.vertex) := by
  by_cases long : ∃ i,0<M.inner i
  · obtain ⟨i,hi⟩ := long
    obtain ⟨E,inner⟩ := M.ear_from_link i hi
    exact Or.inl ⟨E,E.simple simple (E.safe_at_internal inner)⟩
  · have short (i) : M.inner i=0 := Nat.eq_zero_of_not_pos (fun h => long ⟨i,h⟩)
    by_cases all : Function.Surjective M.vertex
    · obtain ⟨E⟩ := M.has_ear proper
      exact Or.inl ⟨E,E.simple simple (E.safe_when_spanning short all)⟩
    · exact Or.inr ⟨short,all⟩

end DistinctCycleLengths.RigidApex.LinkModel
