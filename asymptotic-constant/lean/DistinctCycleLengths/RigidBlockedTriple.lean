module
public import DistinctCycleLengths.RigidSeparatedPair
public import DistinctCycleLengths.RigidBGConnectivity
public import DistinctCycleLengths.RigidCoreLabels

/-! If deleting a prescribed triple disconnects the graph, the reachable
shore exhibits a three-edge cut containing all three edges. Two independent
members of that cut already satisfy the full pair estimate. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cutLabels (S : Finset V) := univ.image (fun t : ↥(crossEdges G S Sᶜ) => (crossingLabel G S t).val)

theorem cutLabels_card (S : Finset V) : (cutLabels G S).card=(crossEdges G S Sᶜ).card := by
  let inj : Function.Injective (fun t : ↥(crossEdges G S Sᶜ) => (crossingLabel G S t).val) :=
    fun _ _ h => Sum.inr.inj ((splitLabel_injective G S) (Subtype.ext h))
  rw [cutLabels,card_image_of_injective _ inj,card_univ,Fintype.card_coe]

theorem three_cut_lower (rigid : VertexConnectivity G 3) (S : Finset V) {a b : V} (ha : a∈S) (hb : b∉S) :
    3≤(cutLabels G S).card := by
  by_contra! small
  let X := cutLabels G S
  have low : 1+X.card≤3 := by dsimp [X];omega
  have conn := connectivity_delete_finset G X 1
    (show VertexConnectivity G (1+X.card) from ⟨low.trans_lt rigid.1,fun r h => rigid.2 r (h.trans_le low)⟩)
  have cross {u v : V} (hu : u∈S) (hv : v∉S) (edge : G.Adj u v) : s(u,v)∈X := by
    let t : ↥(crossEdges G S Sᶜ) := ⟨(u,v),(cross_mem G).mpr ⟨hu,mem_compl.mpr hv,edge⟩⟩
    exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
  let col (x : V) := decide (x∈S)
  have ok (u : V) (_ : u∉(∅ : Finset V)) (v : V) (_ : v∉(∅ : Finset V))
      (edge : (G.deleteEdges (X:Set (Sym2 V))).Adj u v) : col u=col v := by
    obtain ⟨uv,safe⟩ := SimpleGraph.deleteEdges_adj.mp edge
    apply decide_eq_decide.mpr;constructor
    · intro hu;by_contra hv;exact safe (cross hu hv uv)
    · intro hv;by_contra hu;exact safe (Sym2.eq_swap ▸ cross hv hu uv.symm)
  have same := conn.2 ∅ (by simp) col ok a (by simp) b (by simp)
  simp [col,ha,hb] at same

theorem blocked_triple_count (rigid : VertexConnectivity G 3) (e f g : G.edgeSet)
    (apart : disjointEdges G e f) (bad : ¬(G.deleteEdges {e.val,f.val,g.val}).Connected) :
    sizeRank G-1 ≤ (cyclePairs (ends G) e f).card := by
  let K : Finset (Sym2 V) := {e.val,f.val,g.val}
  let H := G.deleteEdges (K:Set (Sym2 V))
  have no : ¬H.Connected := by simpa [H,K] using bad
  have non : Nonempty V := (connected G (by decide : 0<3) rigid).nonempty
  obtain ⟨a,b,ab⟩ : ∃ a b : V,¬H.Reachable a b := by
    by_contra! all
    exact no ⟨all⟩
  let S := univ.filter (fun t => H.Reachable a t)
  have ha : a∈S := mem_filter.mpr ⟨mem_univ _,Reachable.refl a⟩
  have hb : b∉S := fun h => ab (mem_filter.mp h).2
  have sub : cutLabels G S⊆K := by
    rintro t ht
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht
    obtain ⟨l,r,edge⟩ := (cross_mem G).mp p.property
    by_contra h
    have adj : H.Adj p.val.1 p.val.2 := SimpleGraph.deleteEdges_adj.mpr ⟨edge,h⟩
    exact mem_compl.mp r (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp l).2.trans adj.reachable⟩)
  have cap : K.card≤3 := by
    have h := card_insert_le e.val ({f.val,g.val}:Finset (Sym2 V))
    have k := card_insert_le f.val ({g.val}:Finset (Sym2 V))
    rw [card_singleton] at k
    change ({e.val,f.val,g.val}:Finset (Sym2 V)).card≤3;omega
  have same : cutLabels G S=K := Finset.eq_of_subset_of_card_le sub
    (cap.trans (three_cut_lower G rigid S ha hb))
  have lift (t : G.edgeSet) (ht : t.val∈K) : ∃ p : ↥(crossEdges G S Sᶜ),crossingLabel G S p=t := by
    rw [←same] at ht
    obtain ⟨p,_,eq⟩ := mem_image.mp ht
    exact ⟨p,Subtype.ext eq⟩
  obtain ⟨p,hp⟩ := lift e (by simp [K])
  obtain ⟨q,hq⟩ := lift f (by simp [K])
  have few : (crossEdges G S Sᶜ).card≤3 := by rw [←cutLabels_card G S,same];exact cap
  rw [←hp,←hq] at apart ⊢
  exact separated_pair_count G S p q rigid few apart

end DistinctCycleLengths.RigidApex
