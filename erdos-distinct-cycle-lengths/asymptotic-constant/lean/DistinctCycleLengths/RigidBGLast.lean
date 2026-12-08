module
public import DistinctCycleLengths.RigidBGExtend

/-! Successive augmentations fill the actual edge set. Minimum degree three
forces the last ear to be a single edge, hence deleting it recovers the
prescribed rigid subdivision prior to the final augmentation. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

theorem full_vertices (full : Function.Surjective M.edge) : Function.Surjective M.vertex := by
  intro z
  have cap := degree_lower F.graph F.rigid z
  obtain ⟨t,ht⟩ := (card_pos (s := F.graph.incidenceFinset z)).mp (by
    rw [F.graph.card_incidenceFinset_eq_degree];omega)
  have mem := (SimpleGraph.mem_incidenceFinset (G := F.graph)).mp ht
  obtain ⟨s,hs⟩ := full ⟨t,mem.1⟩
  exact M.drawing.endpoints_used t ⟨s,congrArg Subtype.val hs⟩ z mem.2

theorem full_short (full : Function.Surjective M.edge) (i) : M.inner i=0 := by
  by_contra! pos
  let j : Fin (M.inner i) := ⟨0,by omega⟩
  let x := M.vertex (.inr ⟨i,j⟩)
  have inc : F.graph.incidenceFinset x ⊆ {(M.edge ⟨i,j.succ⟩).val,(M.edge ⟨i,j.castSucc⟩).val} := by
    intro t ht
    have mem := (SimpleGraph.mem_incidenceFinset (G := F.graph)).mp ht
    obtain ⟨s,hs⟩ := full ⟨t,mem.1⟩
    have eq : (M.edge s).val=t := congrArg Subtype.val hs
    have hit := mem.2
    rw [←eq,←M.incidence] at hit
    rcases Sym2.mem_iff.mp hit with h|h
    · have st := (start_internal M.graph M.inner s i j).mp (M.vertex.injective h.symm)
      rw [←eq,st];simp
    · have st := (end_internal M.graph M.inner s i j).mp (M.vertex.injective h.symm)
      rw [←eq,st];simp
  have cap := (card_le_card inc).trans (card_insert_le ..)
  rw [card_singleton,F.graph.card_incidenceFinset_eq_degree] at cap
  have low := degree_lower F.graph F.rigid x
  omega

structure LastEdge (M : LinkModel F) (e : F.Edge) : Prop where
  cover : Function.Surjective M.vertex
  only_missing : ∀ f : F.Edge, f∈Set.range M.edge ↔ f≠e

theorem before_last (mark : F.Edge) (included : mark∈Set.range M.edge) (proper : ¬Function.Surjective M.edge) :
    ∃ D : LinkModel F, ∃ E : D.Ear, mark∈Set.range D.edge ∧ Function.Surjective E.extended.edge := by
  let left (S : LinkModel F) := Fintype.card F.Edge-Fintype.card (Seg S.inner)
  suffices h : ∀ k : ℕ,∀ (S : LinkModel F),left S=k → mark∈Set.range S.edge → ¬Function.Surjective S.edge →
      ∃ D : LinkModel F, ∃ E : D.Ear, mark∈Set.range D.edge ∧ Function.Surjective E.extended.edge by
    exact h _ M rfl included proper
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S eq inc nonfull
    obtain ⟨E⟩ := S.has_ear nonfull
    by_cases final : Function.Surjective E.extended.edge
    · exact ⟨S,E,inc,final⟩
    · have upper := Fintype.card_le_of_injective _ E.extended.edge.injective
      have grows := E.size_increases
      apply ih (left E.extended) _ E.extended rfl (E.old_edges inc) final
      dsimp only [left] at eq ⊢;omega

theorem last_edge (E : M.Ear) (full : Function.Surjective E.extended.edge) :
    ∃ e : F.Edge, LastEdge M e := by
  let U := E.extensionArc
  have zero : U.inner=0 := E.extended.full_short full none
  let fresh := E.extended.edge ⟨none,0⟩
  have past (f : F.Edge) (keep : f∈Set.range M.edge) : f≠fresh := by
    obtain ⟨s,rfl⟩ := keep
    obtain ⟨⟨i,t⟩,hs⟩ := E.pins.priorEdge_bijective.2 s
    subst s
    intro eq
    have same : E.extended.edge ⟨some i,t⟩=E.extended.edge ⟨none,0⟩ := eq
    exact Option.some_ne_none _ (congrArg Sigma.fst (E.extended.edge.injective same))
  refine ⟨fresh,?_,fun f => ⟨past f,?_⟩⟩
  · intro z
    obtain ⟨(v|⟨(_|i),t⟩),eq⟩ := E.extended.full_vertices full z
    · exact ⟨E.pins.priorNode (.inl v),eq⟩
    · have h : t.val<U.inner := t.isLt
      omega
    · exact ⟨E.pins.priorNode (.inr ⟨i,t⟩),eq⟩
  · intro ne
    obtain ⟨⟨(_|i),t⟩,eq⟩ := full f
    · have lim : t.val<U.inner+1 := t.isLt
      have z : t=0 := Fin.ext (by change t.val=0;omega)
      subst t
      exact (ne eq.symm).elim
    · exact ⟨E.pins.priorEdge ⟨i,t⟩,eq⟩

theorem last_edge_avoiding (mark : F.Edge) (included : mark∈Set.range M.edge)
    (proper : ¬Function.Surjective M.edge) :
    ∃ D : LinkModel F, ∃ e : F.Edge,e≠mark ∧ LastEdge D e := by
  obtain ⟨D,E,inc,full⟩ := M.before_last mark included proper
  obtain ⟨e,last⟩ := D.last_edge E full
  exact ⟨D,e,Ne.symm ((last.only_missing mark).mp inc),last⟩

end DistinctCycleLengths.RigidApex.LinkModel
