module
public import DistinctCycleLengths.MengerTheorem
public import DistinctCycleLengths.RigidBridgePaths

/-! Disjoint paths between terminal sets for the cut definition of vertex
connectivity, and a simple path through a prescribed edge in a block. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset HadwigerLean
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}

theorem menger_linkage {k : ℕ} (conn : VertexConnectivity G k) (A B : Finset X)
    (ha : k≤A.card) (hb : k≤B.card) : ∃ (P : IndexedPairs (Fin k) X) (_L : IndexedLinkage G P),
      (∀ i,P.start i∈A) ∧ (∀ i,P.finish i∈B) := by
  apply SetMenger.exists_linkage_of_separator_lower_bound
  intro Q sep
  by_contra! small
  obtain ⟨u,hu,un⟩ := exists_mem_notMem_of_card_lt_card (small.trans_le ha)
  obtain ⟨v,hv,vn⟩ := exists_mem_notMem_of_card_lt_card (small.trans_le hb)
  let a : ↑(Qᶜ : Set X) := ⟨u,un⟩
  let b : ↑(Qᶜ : Set X) := ⟨v,vn⟩
  let p := ((connect_after_removing G conn Q small) a b).some.toPath
  let f := SimpleGraph.Embedding.induce (G := G) (Qᶜ : Set X)
  obtain ⟨x,hq,hit⟩ := sep u hu v hv (p.mapEmbedding f)
  change x∈(p.val.map f.toHom).support at hit
  rw [Walk.support_map] at hit
  obtain ⟨z,_,eq⟩ := List.mem_map.mp hit
  change z.val=x at eq
  exact z.property (eq ▸ hq)

variable {Y : Type*}

theorem ordered_two (f : Fin 2 → Y) (inj : Function.Injective f) {a b : Y}
    (tags : ∀ i,f i=a ∨ f i=b) : ∃ i j,i≠j ∧ f i=a ∧ f j=b := by
  have ne : f 0≠f 1 := inj.ne (by decide)
  rcases tags 0 with h|h <;> rcases tags 1 with k|k
  · exact (ne (h.trans k.symm)).elim
  · exact ⟨0,1,by decide,h,k⟩
  · exact ⟨1,0,by decide,k,h⟩
  · exact (ne (h.trans k.symm)).elim

omit [Fintype X] [DecidableEq X] in
theorem link_walk {a b x y : X} (p : G.Path a x) (q : G.Path b y)
    (dis : Disjoint (pathVertexSet p) (pathVertexSet q)) (adj : G.Adj x y) :
    ∃ w : G.Walk a b,w.IsPath ∧ s(x,y)∈w.edges := by
  let z := p.val.append (.cons adj q.val.reverse)
  refine ⟨z,?_,?_⟩
  · rw [Walk.isPath_def]
    rw [show z.support=p.val.support ++ q.val.reverse.support by simp [z,Walk.support_append]]
    apply p.property.support_nodup.append q.property.reverse.support_nodup
    intro v hv hw
    exact (Set.disjoint_left.mp dis : ∀ ⦃t⦄,t∈pathVertexSet p → t∉pathVertexSet q) hv (by simpa [pathVertexSet] using hw)
  · simp [z,Walk.edges_append]

theorem path_through_edge (conn : VertexConnectivity G 2) {a b x y : X} (ab : a≠b) (xy : G.Adj x y) :
    ∃ w : G.Walk a b,w.IsPath ∧ s(x,y)∈w.edges := by
  let A : Finset X := {a,b}
  let B : Finset X := {x,y}
  obtain ⟨P,L,left,right⟩ := menger_linkage conn A B (by simp [A,ab]) (by simp [B,xy.ne])
  obtain ⟨i,j,ne,ai,bj⟩ := ordered_two P.start L.start_injective
    (fun k => by simpa [A] using left k)
  have fd := L.finish_injective.ne ne
  have u := right i;have v := right j
  simp only [B,mem_insert,mem_singleton] at u v
  have eq : s(P.finish i,P.finish j)=s(x,y) := by
    rcases u with h|h <;> rcases v with k|k
    · exact (fd (h.trans k.symm)).elim
    · rw [h,k]
    · rw [h,k,Sym2.eq_swap]
    · exact (fd (h.trans k.symm)).elim
  have adj : G.Adj (P.finish i) (P.finish j) :=
    G.mem_edgeSet.mp (eq ▸ G.mem_edgeSet.mpr xy)
  obtain ⟨w,hw,he⟩ := link_walk (L.path i) (L.path j) (L.disjoint ne) adj
  exact ⟨w.copy ai bj,(Walk.isPath_copy ..).mpr hw,by simpa only [Walk.edges_copy,←eq] using he⟩

end DistinctCycleLengths.RigidApex
