module
public import DistinctCycleLengths.RigidCycleTransport

/-! Counting the lifts of all paths in F-v over pairs of spokes, grouped
by the two actual incident edges used. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def markedCycles (a : G.edgeSet) := (actualCycles G).filter (fun c => a ∈ c)

theorem spoke_paths (h : VertexConnectivity G 3) (v : V)
    (P : Finset (Finset (G.neighborSet v))) (two : ∀ p∈P,p.card=2)
    (keep : Finset (G.neighborSet v)) (subset : ∀ p∈P, keep ⊆ p) :
    P.card * ((Deleted G v).edgeFinset.card+1-Fintype.card (Off v)+1) ≤
      ((actualCycles G).filter (fun c => ∀ i∈keep, originalEdge G v (.inr i) ∈ c)).card := by
  classical
  let Y := Deleted G v
  let site := apexSite G v
  have choice (p : ↥P) : ∃ i j, i≠j ∧ p.val={i,j} := card_eq_two.mp (two p.val p.property)
  choose i j pair_ne pair_eq using choice
  have sites (p : ↥P) : site (i p) ≠ site (j p) :=
    fun eq => pair_ne p (Subtype.ext (congrArg (fun z : Off v => z.val) eq))
  let paths (p : ↥P) := univ.filter (PathSet (ends Y) (site (i p)) (site (j p)))
  let C := (actualCycles G).filter (fun c => ∀ a∈keep, originalEdge G v (.inr a) ∈ c)
  let lift (x : (p : ↥P) × ↥(paths p)) : Finset G.edgeSet :=
    (x.2.val.disjSum x.1.val).map (edgeEmbedding v)
  have valid (x : (p : ↥P) × ↥(paths p)) : lift x ∈ C := by
    obtain ⟨p,s⟩ := x
    have cycle := close_spokes Y site (sites p) (mem_filter.mp s.property).2
    rw [← pair_eq p] at cycle
    refine mem_filter.mpr ⟨actual_cycle cycle,?_⟩
    intro k hk
    apply mem_map_of_mem (edgeEmbedding v) (a := Sum.inr k)
    simpa using subset p.val p.property hk
  let f (x : (p : ↥P) × ↥(paths p)) : ↥C := ⟨lift x,valid x⟩
  have inject : Function.Injective f := by
    rintro ⟨p,s⟩ ⟨q,t⟩ eq
    have same : s.val.disjSum p.val = t.val.disjSum q.val :=
      map_injective (edgeEmbedding v) (congrArg (fun z : ↥C => z.val) eq)
    have pq : p=q := Subtype.ext (by simpa using congrArg Finset.toRight same)
    subst q
    have st : s=t := Subtype.ext (by simpa using congrArg Finset.toLeft same)
    rw [st]
  have count := Fintype.card_le_of_injective f inject
  rw [Fintype.card_sigma,Fintype.card_coe] at count
  have lc (p : ↥P) : Y.edgeFinset.card+1-Fintype.card (Off v)+1 ≤ Fintype.card ↥(paths p) := by
    rw [Fintype.card_coe]
    exact simple_paths_lower Y (vertexConnectivity_delete (k := 2) G h v) (sites p)
  apply le_trans _ count
  simpa [Y] using (sum_le_sum (s := (univ : Finset ↥P)) (fun p _ => lc p))

/-- At any vertex, the total number of cycles is at least its number of
unordered spoke pairs times the lower bound on apex-deleted paths. -/
theorem degree_cycle_lower (h : VertexConnectivity G 3) (v : V) :
    (G.degree v).choose 2 * ((Deleted G v).edgeFinset.card+1-Fintype.card (Off v)+1) ≤
      (actualCycles G).card := by
  let P := (univ : Finset (G.neighborSet v)).powersetCard 2
  have two (p) (hp : p ∈ P) := (mem_powersetCard.mp hp).2
  have h := spoke_paths G h v P two ∅ (fun _ _ => empty_subset _)
  simpa [P,card_powersetCard,G.card_neighborSet_eq_degree] using h

theorem degree_marked_lower (h : VertexConnectivity G 3) (v : V) (e : G.neighborSet v) :
    (G.degree v-1) * ((Deleted G v).edgeFinset.card+1-Fintype.card (Off v)+1) ≤
      (markedCycles G (originalEdge G v (.inr e))).card := by
  classical
  let S := (univ : Finset (G.neighborSet v)).erase e
  let P := S.image (fun j => ({e,j} : Finset (G.neighborSet v)))
  have per (p) (hp : p ∈ P) : p.card = 2 ∧ {e} ⊆ p := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    simp [(mem_erase.mp hj).1.symm]
  have h := spoke_paths G h v P (fun p hp => (per p hp).1) {e} (fun p hp => (per p hp).2)
  have inj : Set.InjOn (fun j : G.neighborSet v => ({e,j} : Finset _)) ↑S := by
    intro a ha b _ eq
    change ({e,a} : Finset _) = {e,b} at eq
    have mem : a ∈ ({e,b} : Finset _) := by rw [← eq]; simp
    exact mem_singleton.mp ((mem_insert.mp mem).resolve_left (mem_erase.mp ha).1)
  have sz : P.card = G.degree v-1 := by
    change (S.image _).card = _
    rw [card_image_of_injOn inj]
    change (univ.erase e).card = _
    rw [card_erase_of_mem (mem_univ _),card_univ,G.card_neighborSet_eq_degree]
  simpa [sz,markedCycles] using h

end DistinctCycleLengths.RigidApex
