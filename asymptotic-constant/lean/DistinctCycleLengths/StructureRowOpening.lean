module
public import DistinctCycleLengths.StructureRankInventory

/-! Actual output rows of a finite opening of a labelled graph. Each new
edge receives the sum of a nonempty group of original edge lengths. The
groups are disjoint across the entire output, so preservation of cycles
as edge sets implies a length-preserving injection of all output cycles. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Subdivision Exhaustion Stations
open scoped Classical Topology
noncomputable section

structure RowOpening {m n : ℕ} (G : Edges m n) where
  rows : ℕ
  edges : Fin rows→ℕ
  verts : Fin rows→ℕ
  graph : ∀ i,Edges (edges i) (verts i)
  decoration : ∀ i,Row (graph i)
  connected : ∀ i,connectedOn (graph i) univ univ=true
  group : (i : Fin rows) → Fin (edges i) → Finset (Fin m)
  nonempty : ∀ i e,(group i e).Nonempty
  separate : ∀ a b : (i : Fin rows) × Fin (edges i), a≠b → Disjoint (group a.1 a.2) (group b.1 b.2)
  cycles : ∀ i c,c∈Mesh.cycles (graph i) → c.biUnion (group i) ∈ Mesh.cycles G

namespace RowOpening
variable {m n : ℕ} {G : Edges m n} (s : RowOpening G)
abbrev Label := (i : Fin s.rows) × Fin (s.edges i)
abbrev Circuit := (i : Fin s.rows) × ↥(Mesh.cycles (s.graph i))
def embed (i : Fin s.rows) : Fin (s.edges i) ↪ s.Label := ⟨fun e => ⟨i,e⟩,fun _ _ eq => by simpa using eq⟩
def packed (c : s.Circuit) := c.2.val.map (s.embed c.1)
def original (c : s.Circuit) : ↥(Mesh.cycles G) := ⟨c.2.val.biUnion (s.group c.1),s.cycles _ _ c.2.property⟩

theorem packed_nonempty (c : s.Circuit) : (s.packed c).Nonempty :=
  ((mem_cycles_iff _ _).mp c.2.property).1.1.map

theorem packed_injective : Function.Injective s.packed := by
  rintro ⟨i,c⟩ ⟨j,d⟩ eq
  obtain ⟨_,he⟩ := s.packed_nonempty ⟨i,c⟩
  have he' := eq ▸ he
  obtain ⟨u,_,rfl⟩ := mem_map.mp he
  obtain ⟨v,_,hh⟩ := mem_map.mp he'
  have ji : j=i := congrArg Sigma.fst hh
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (map_injective _ eq))

theorem original_union (c : s.Circuit) :
    (s.original c).val = (s.packed c).biUnion (fun a => s.group a.1 a.2) := by
  ext z; simp [original,packed,embed]; rfl

theorem original_injective : Function.Injective s.original := by
  intro c d same
  have h := congrArg Subtype.val same
  rw [s.original_union c,s.original_union d] at h
  have pick (a : s.Label) (A : Finset s.Label) {e : Fin m} (hit : e∈s.group a.1 a.2)
      (has : e∈A.biUnion (fun t => s.group t.1 t.2)) : a∈A := by
    obtain ⟨b,hb,he⟩ := mem_biUnion.mp has
    by_cases eq : a=b
    · exact eq ▸ hb
    · exact False.elim (disjoint_left.mp (s.separate _ _ eq) hit he)
  apply s.packed_injective
  ext a
  obtain ⟨e,he⟩ := s.nonempty a.1 a.2
  exact ⟨fun ha => pick a _ he (h ▸ mem_biUnion.mpr ⟨a,ha,he⟩),
    fun ha => pick a _ he (h.symm ▸ mem_biUnion.mpr ⟨a,ha,he⟩)⟩

def lengths (i : Fin s.rows) (x : Fin m→ℝ) (e : Fin (s.edges i)) := lengthOn (s.group i e) x

theorem measurable_lengths (i) : Measurable (s.lengths i) := Measurable.of_eval fun e => measurable_lengthOn (s.group i e)

theorem positive_lengths (i) {x : Fin m→ℝ} (pos : ∀e,0<x e) (e) : 0<s.lengths i x e :=
  sum_pos (fun a _ => pos a) (s.nonempty i e)

theorem length_eq (i : Fin s.rows) (c : Finset (Fin (s.edges i))) (x : Fin m→ℝ) :
    lengthOn c (s.lengths i x) = lengthOn (c.biUnion (s.group i)) x := by
  exact (sum_biUnion (fun e _ f _ ne => s.separate ⟨i,e⟩ ⟨i,f⟩ (fun eq => ne (by simpa using eq)))).symm

theorem total_length (x : Fin m→ℝ) (pos : ∀e,0≤x e) :
    ∑ i,lengthOn univ (s.lengths i x) ≤ lengthOn univ x := by
  change (∑ i,∑ e,s.lengths i x e) ≤ _
  rw [← Fintype.sum_sigma']
  change (∑ a : s.Label, ∑ e∈s.group a.1 a.2,x e) ≤ _
  rw [← sum_biUnion (fun a _ b _ ne => s.separate a b ne)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => pos e)

end RowOpening
end
end DistinctCycleLengths.Structure
