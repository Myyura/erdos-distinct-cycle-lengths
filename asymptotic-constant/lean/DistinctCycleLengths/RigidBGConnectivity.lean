module
public import DistinctCycleLengths.RigidBridgePaths

/-! Barnette–Grünbaum edge augmentation preserves vertex connectivity three.
The two possible new ends of the added edge may subdivide distinct links,
including links which have one end in common. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset
open scoped Classical
variable {V P : Type*} [Fintype V] [DecidableEq V]

theorem connectivity_delete_finset (G : SimpleGraph V) (s : Finset (Sym2 V)) (k : ℕ)
    (h : VertexConnectivity G (k+s.card)) : VertexConnectivity (G.deleteEdges (s:Set (Sym2 V))) k := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty => simpa using h
  | @insert t s fresh ih =>
    let a := t.out.1
    let b := t.out.2
    have rep : s(a,b)=t := t.out_eq
    rw [card_insert_of_notMem fresh] at h
    have start : VertexConnectivity G (k+s.card+1) := by simpa [Nat.add_assoc] using h
    have reduced := ih (G.deleteEdges {s(a,b)}) (connectivity_erase_edge G start a b)
    simpa only [deleteEdges_deleteEdges,coe_insert,Set.singleton_union,rep] using reduced

variable [Fintype P] [DecidableEq P]
variable (G : SimpleGraph V) (K : SimpleGraph (V ⊕ P))
variable (label : P ↪ G.edgeSet)

omit [DecidableEq P] in
theorem bg_connectivity (rigid : VertexConnectivity G 3)
    (old : ∀ u v, G.Adj u v → (∀ j, (label j).val≠s(u,v)) → K.Adj (.inl u) (.inl v))
    (legs : ∀ j v,v∈(label j).val → K.Adj (.inl v) (.inr j))
    (third : ∀ j, (∃ z,z∉(label j).val ∧ K.Adj (.inr j) (.inl z)) ∨
                  (∃ t,t≠j ∧ K.Adj (.inr j) (.inr t))) :
    VertexConnectivity K 3 := by
  classical
  refine ⟨by rw [Fintype.card_sum];have := rigid.1;omega,?_⟩
  intro r small c mono
  let L := r.toLeft
  let R := r.toRight
  let tags := R.image (fun j => (label j).val)
  have sr : L.card+R.card=r.card := card_toLeft_add_card_toRight
  have cap : tags.card≤R.card := card_image_le
  have oldConn : VertexConnectivity (G.deleteEdges (tags:Set (Sym2 V))) (L.card+1) := by
    apply connectivity_delete_finset
    have low : L.card+1+tags.card≤3 := by omega
    exact ⟨low.trans_lt rigid.1,fun B sz => rigid.2 B (sz.trans_le low)⟩
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := L) (t := univ)
    (by rw [card_univ];have := rigid.1;omega)
  have sl (v : V) : Sum.inl v∉r ↔ v∉L := not_congr mem_toLeft.symm
  have sr' (v : P) : Sum.inr v∉r ↔ v∉R := not_congr mem_toRight.symm
  have allOld (w : V) (nw : w∉L) : c (.inl w)=c (.inl z) := by
    apply oldConn.2 L (Nat.lt_succ_self _) (c ∘ Sum.inl) _ w nw z hz
    intro a ha b hb adj
    obtain ⟨ab,stay⟩ := deleteEdges_adj.mp adj
    by_cases ex : ∃ j, (label j).val=s(a,b)
    · obtain ⟨i,hi⟩ := ex
      have live : i∉R := fun bad => stay (mem_image.mpr ⟨i,bad,hi⟩)
      have al := mono _ ((sl a).mpr ha) _ ((sr' i).mpr live) (legs i a (hi ▸ Sym2.mem_mk_left ..))
      have bl := mono _ ((sl b).mpr hb) _ ((sr' i).mpr live) (legs i b (hi ▸ Sym2.mem_mk_right ..))
      exact al.trans bl.symm
    · exact mono _ ((sl a).mpr ha) _ ((sl b).mpr hb) (old a b ab (fun j hit => ex ⟨j,hit⟩))
  have allNew (i : P) (nw : i∉R) : c (.inr i)=c (.inl z) := by
    have leg (j : P) (hj : j∉R) (t : V) (ht : t∈(label j).val) (keep : t∉L) :
        c (.inr j)=c (.inl z) :=
      (mono _ ((sr' j).mpr hj) _ ((sl t).mpr keep) (legs j t ht).symm).trans (allOld t keep)
    by_cases ex : ∃ t∈(label i).val,t∉L
    · obtain ⟨t,ht,keep⟩ := ex;exact leg i nw t ht keep
    push Not at ex
    let a := (label i).val.out.1
    let b := (label i).val.out.2
    have se : s(a,b)=(label i).val := (label i).val.out_eq
    have ne : a≠b := (G.mem_edgeSet.mp (se.symm ▸ (label i).property)).ne
    have inside : {a,b} ⊆ L := by
      intro x hx;apply ex
      simpa only [← se,Sym2.mem_iff,mem_insert,mem_singleton] using hx
    have size := card_le_card inside
    rw [card_pair ne] at size
    have eq : L={a,b} := (eq_of_subset_of_card_le inside (by rw [card_pair ne];omega)).symm
    have empty : R=∅ := card_eq_zero.mp (by omega)
    have memL (t : V) : t∈L ↔ t∈(label i).val := by simp [eq,←se,Sym2.mem_iff]
    rcases third i with ⟨t,ht,adj⟩|⟨j,diff,adj⟩
    · have fresh : t∉L := fun f => ht ((memL t).mp f)
      exact (mono _ ((sr' i).mpr nw) _ ((sl t).mpr fresh) adj).trans (allOld t fresh)
    · have avail : ∃ t∈(label j).val,t∉L := by
        by_contra! none
        have inc : ∀ t∈(label j).val,t∈(label i).val := fun t h => (memL _).mp (none t h)
        have es := (label j).val.out_eq
        let w := (label j).val.out.1
        let y := (label j).val.out.2
        have ej : s(w,y)=(label j).val := es
        have wy : w≠y := (G.mem_edgeSet.mp (ej.symm ▸ (label j).property)).ne
        have ha := inc w (ej ▸ Sym2.mem_mk_left ..)
        have hb := inc y (ej ▸ Sym2.mem_mk_right ..)
        rw [←se,Sym2.mem_iff] at ha hb
        apply diff
        apply label.injective;apply Subtype.ext;rw [←ej,←se]
        apply Sym2.eq_iff.mpr;grind
      obtain ⟨t,ht,keep⟩ := avail
      have nj : j∉R := by simp [empty]
      exact (mono _ ((sr' i).mpr nw) _ ((sr' j).mpr nj) adj).trans (leg j nj t ht keep)
  have all (u) (hu : u∉r) : c u=c (.inl z) := by
    cases u with
    | inl x => exact allOld x ((sl x).mp hu)
    | inr j => exact allNew j ((sr' j).mp hu)
  exact fun a ha b hb => (all a ha).trans (all b hb).symm

end DistinctCycleLengths.RigidApex
