module
public import DistinctCycleLengths.RigidSpokeCount

/-! The first stage of the rigid-cycle estimate. All edge and cycle
families are those of the original simple graph. The only external
pair estimate concerns vertex-disjoint edges (Alahmadi et al., Cor. 6). -/

@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def sizeRank := G.edgeFinset.card+1-Fintype.card V
def maxDegree := (univ : Finset V).sup (fun v => G.degree v)
def apexNumber := sizeRank G + 1 - maxDegree G

def disjointEdges (e f : G.edgeSet) : Prop := ∀ v : V, v ∈ e.val → v ∉ f.val

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem realize_spoke {v : V} (e : G.edgeSet) (hv : v ∈ e.val) :
    ∃ i : G.neighborSet v, e = originalEdge G v (.inr i) := by
  have h := Sym2.other_spec hv
  let i : G.neighborSet v := ⟨Sym2.Mem.other hv,(G.mem_edgeSet).mp (h.symm ▸ e.property)⟩
  refine ⟨i,Subtype.ext ?_⟩
  exact h.symm.trans (Sym2.eq_swap ..)

theorem rank_ge_degree (h : VertexConnectivity G 3) (v : V) : (G.degree v:ℤ) ≤ rank G := by
  let Y := Deleted G v
  have hy := vertexConnectivity_delete (k := 2) G h v
  have hs : (∑ _ : Off v, 2) ≤ ∑ z : Off v, Y.degree z :=
    sum_le_sum (fun z _ => degree_lower Y hy z)
  rw [Y.sum_degrees_eq_twice_card_edges] at hs
  have le : Fintype.card (Off v) ≤ Y.edgeFinset.card := by
    simpa [Nat.mul_comm] using hs
  have hc : (1:ℤ) ≤ rank Y := by
    unfold rank
    exact (by omega : (1:ℤ) ≤ (Y.edgeFinset.card : ℤ) - Fintype.card (Off v) + 1)
  have hr := rank_delete G v
  change rank Y = _ at hr
  omega

theorem rank_eq_cast (h : VertexConnectivity G 3) : rank G = (sizeRank G:ℤ) := by
  have vn : Nonempty V := Fintype.card_pos_iff.mp (by have := h.1; omega)
  have hpos := rank_ge_degree G h vn.some
  unfold rank sizeRank at *
  omega

theorem max_degree_data (h : VertexConnectivity G 3) :
    3 ≤ maxDegree G ∧ maxDegree G ≤ sizeRank G ∧ ∃ v, G.degree v = maxDegree G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := h.1; omega)
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup (s := (univ : Finset V)) univ_nonempty (fun x => G.degree x)
  have d := degree_lower G h v
  have r := rank_ge_degree G h v
  rw [rank_eq_cast G h] at r
  change maxDegree G = G.degree v at hv
  rw [hv]
  exact ⟨d,by exact_mod_cast r,⟨_,rfl⟩⟩

theorem apex_pairs_lower (h : VertexConnectivity G 3)
    (code : ∀ e f : G.edgeSet, disjointEdges G e f → apexNumber G ≤ (cyclePairs (ends G) e f).card)
    {e f : G.edgeSet} (hn : e≠f) :
    apexNumber G ≤ (cyclePairs (ends G) e f).card := by
  obtain ⟨d,m,_⟩ := max_degree_data G h
  by_cases di : disjointEdges G e f
  · exact code e f di
  · unfold disjointEdges at di
    push Not at di
    obtain ⟨v,ve,vf⟩ := di
    obtain ⟨i,rfl⟩ := realize_spoke G e ve
    obtain ⟨j,rfl⟩ := realize_spoke G f vf
    have eq := adjacent_actual (G := G) h v i j (fun z => hn (z ▸ rfl))
    have hd : G.degree v ≤ maxDegree G := le_sup (f := fun x => G.degree x) (mem_univ v)
    rw [rank_eq_cast G h] at eq
    unfold apexNumber
    omega

theorem all_pairs_lower (h : VertexConnectivity G 3)
    (code : ∀ e f : G.edgeSet, disjointEdges G e f → sizeRank G-1 ≤ (cyclePairs (ends G) e f).card)
    {e f : G.edgeSet} (hn : e≠f) :
    apexNumber G ≤ (cyclePairs (ends G) e f).card :=
  apex_pairs_lower G h (fun a b hab => by
    have := code a b hab
    have := (max_degree_data G h).1
    unfold apexNumber
    omega) hn

theorem spoke_use (v : V) {T : Finset G.edgeSet} (hT : T ∈ actualCycles G) :
    (univ.filter (fun i : G.neighborSet v => originalEdge G v (.inr i) ∈ T)).card ≤ 2 := by
  let o (i : G.neighborSet v) := originalEdge G v (.inr i)
  let S := univ.filter (fun i : G.neighborSet v => o i ∈ T)
  have oi : Function.Injective o := fun _ _ eq => Sum.inr.inj ((labels_bijective G v).1 eq)
  have inside : S.image o ⊆ T := by
    rintro _ hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  let term (e : G.edgeSet) := ((if (ends G e).1 = v then 1 else 0) + (if (ends G e).2 = v then 1 else 0) : ℕ)
  have val (i : G.neighborSet v) : 1 ≤ term (o i) := by
    have eq : s((ends G (o i)).1,(ends G (o i)).2) = s(i.val,v) := (o i).val.out_eq
    rcases Sym2.eq_iff.mp eq with ⟨_,p⟩|⟨p,_⟩ <;> simp [term,p]
  have smaller : (S.image o).card ≤ ∑ e ∈ S.image o, term e := by
    rw [card_eq_sum_ones]
    apply sum_le_sum; rintro _ hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact val i
  rw [card_image_of_injective S oi] at smaller
  have dg := ((mem_filter.mp hT).2).2 v
  have sub : (∑ e ∈ S.image o,term e) ≤ Mesh.Subdivision.degree (ends G) T v := sum_le_sum_of_subset inside
  change S.card ≤ 2
  omega

end DistinctCycleLengths.RigidApex
