module
public import DistinctCycleLengths.RigidTwoRemote
public import DistinctCycleLengths.RigidTwoSpokePaths
public import DistinctCycleLengths.RigidSplitMarks
public import DistinctCycleLengths.RigidWeakPairs

/-! Labelling all remote paths in the original simple core after an ear
splits two links with a common endpoint. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel.Ear
open SimpleGraph Finset Mesh.Subdivision TwoTrees
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {F : Skeleton} {M : LinkModel F} (E : M.Ear)

theorem remote_labels (simple : M.Simple) (r t : E.pins.Piece) (p q : E.pins.Pos)
    (v u w : M.verts) (pr : p.val=E.pins.origin r) (qt : q.val=E.pins.origin t)
    (pq : p≠q) (uw : u≠w) (vp : M.label p.val=s(v,u)) (vq : M.label q.val=s(v,w))
    (rp : E.pins.pair M.graph r=s(.inl u,.inr p)) (tq : E.pins.pair M.graph t=s(.inl w,.inr q))
    (newEdge : E.extended.label none=s(.inr p,.inr q)) (all : ∀z : E.pins.Pos,z=p ∨ z=q) :
    M.excess≤(((cyclePairs E.extended.graph (some r) (some t)).filter (fun s => none∈s)).card:ℤ) := by
  let H := underlying M.graph
  let R := H.deleteEdges {s(v,u),s(v,w)}
  let N := E.extended
  have original (j : M.links) : M.label j∈H.edgeSet :=
    ⟨M.noloop j,j,Or.inl rfl⟩
  have adjU : H.Adj v u := H.mem_edgeSet.mp (vp ▸ original p.val)
  have adjW : H.Adj v w := H.mem_edgeSet.mp (vq ▸ original q.val)
  let raw (e : R.edgeSet) : H.edgeSet := ⟨e.val,edgeSet_mono (deleteEdges_le _) e.property⟩
  have source (e : R.edgeSet) : ∃k : M.links,M.label k=e.val := by
    have h : H.Adj (ends R e).1 (ends R e).2 := H.mem_edgeSet.mp (by rw [show s((ends R e).1,(ends R e).2)=e.val from e.val.out_eq]; exact (raw e).property)
    obtain ⟨_,k,inc⟩ := h
    exact ⟨k,(Sym2.mk_eq_mk_iff.mpr inc).symm.trans e.val.out_eq⟩
  let key (e : R.edgeSet) := (source e).choose
  have eq (e : R.edgeSet) : M.label (key e)=e.val := (source e).choose_spec
  have ban (e : R.edgeSet) : key e≠p.val ∧ key e≠q.val := by
    have h : e.val∈H.edgeSet\{s(v,u),s(v,w)} := (edgeSet_deleteEdges .. : R.edgeSet=_).subset e.property
    exact ⟨fun hp => h.2 (Or.inl ((eq e).symm.trans ((congrArg M.label hp).trans vp))),
      fun hq => h.2 (Or.inr ((eq e).symm.trans ((congrArg M.label hq).trans vq)))⟩
  have safe (e : R.edgeSet) : key e∉E.pins.selected := by
    intro took
    rcases all ⟨_,took⟩ with a|a
    · exact (ban e).1 (congrArg Subtype.val a)
    · exact (ban e).2 (congrArg Subtype.val a)
  let i : R.edgeSet ↪ N.links := ⟨fun e => some (.inl (key e)),fun a b h => Subtype.ext
    ((eq a).symm.trans ((congrArg M.label (Sum.inl.inj (Option.some.inj h))).trans (eq b)))⟩
  let pins : Bool ↪ E.pins.Pos := ⟨fun b => if b then q else p,by
    intro a b;cases a <;> cases b <;> simp [pq,Ne.symm pq]⟩
  let j := Function.Embedding.sumMap (Function.Embedding.refl M.verts) pins
  have rt : r≠t := fun e => pq (Subtype.ext (pr.trans ((congrArg E.pins.origin e).trans qt.symm)))
  have away (e) : i e≠some r ∧ i e≠some t ∧ i e≠none := by
    refine ⟨fun h => (ban e).1 ((congrArg E.pins.origin (Option.some.inj h)).trans pr.symm),
      fun h => (ban e).2 ((congrArg E.pins.origin (Option.some.inj h)).trans qt.symm),Option.some_ne_none _⟩
  have old (e) : SameEnds (onEnds (fun v => j (.inl v)) (ends R e)) (N.graph (i e)) := by
    apply Sym2.mk_eq_mk_iff.mp
    have ordered : s((ends R e).1,(ends R e).2)=e.val := e.val.out_eq
    have h := congrArg (Sym2.map (Sum.inl : M.verts→M.verts⊕E.pins.Pos)) (ordered.trans (eq e).symm)
    change s(.inl (ends R e).1,.inl (ends R e).2)=E.pins.pair M.graph (.inl (key e))
    simpa only [Sym2.map_mk,Pins.pair,Pins.splitGraph,Pins.endpoint,safe,dite_false,label] using h
  have bound := remote_path_cycles (ends R) N.graph u w i j (some r) (some t) none uw
    (fun h => rt (Option.some.inj h)) (Option.some_ne_none _) (Option.some_ne_none _) away old
    (Sym2.mk_eq_mk_iff.mp rp.symm) (Sym2.mk_eq_mk_iff.mp tq.symm) (Sym2.mk_eq_mk_iff.mp newEdge.symm)
  have paths := paths_after_two_spokes H M.rigid v u w adjU adjW uw
  change sizeRank H-1≤(univ.filter (PathSet (ends R) u w)).card at paths
  have total := paths.trans bound
  let lab (k : M.links) : H.edgeSet := ⟨M.label k,original k⟩
  have card := Fintype.card_le_of_injective lab (fun _ _ h => simple (congrArg Subtype.val h))
  rw [←H.edgeFinset_card] at card
  change (Fintype.card M.links:ℤ)-Fintype.card M.verts≤(((cyclePairs N.graph (some r) (some t)).filter (fun s => none∈s)).card:ℤ)
  unfold sizeRank at total
  omega

end DistinctCycleLengths.RigidApex.LinkModel.Ear
