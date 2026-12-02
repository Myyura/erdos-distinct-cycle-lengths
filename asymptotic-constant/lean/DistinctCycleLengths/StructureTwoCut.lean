module
public import DistinctCycleLengths.StructureSeparators
public import DistinctCycleLengths.MeshSubdivisionBlock

/-! A split at two vertices preserves two-connectivity after adjoining
one virtual edge to each side. All old edge labels and both ports survive. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh.Subdivision
open scoped Classical
variable {E V : Type*} [DecidableEq E] [DecidableEq V] {G : E → V × V}

def alive {X : Type*} (blocked : Option X) (x : X) := some x ≠ blocked

def BiconnectedOn (g : E → V × V) (A : Finset E) (U : Finset V) : Prop :=
  ∀ z : Option V, VertexConnected g (fun v => v ∈ U ∧ alive z v) (· ∈ A)

/-- The virtual edge has label none; every original edge keeps its own label. -/
def augment (P : Part G) (a b : ↥P.verts) : Option ↥P.edges → ↥P.verts × ↥P.verts
  | none => (a,b)
  | some e => P.ends e

theorem augmented_side (P R : Part G) {a b : V} (ne : a≠b)
    (ha : a ∈ P.verts ∩ R.verts) (hb : b ∈ P.verts ∩ R.verts)
    (shared : P.verts ∩ R.verts ⊆ {a,b})
    (hg : BiconnectedOn G (P.edges ∪ R.edges) (P.verts ∪ R.verts)) :
    BiconnectedOn (augment P ⟨a,(mem_inter.mp ha).1⟩ ⟨b,(mem_inter.mp hb).1⟩) univ univ := by
  classical
  let u : ↥P.verts := ⟨a,(mem_inter.mp ha).1⟩
  let v : ↥P.verts := ⟨b,(mem_inter.mp hb).1⟩
  have uv : u ≠ v := fun h => ne (congrArg Subtype.val h)
  intro block
  let ban := block.map Subtype.val
  have surv (x : ↥P.verts) : alive block x ↔ alive ban x.val := by
    cases block with
    | none => simp [alive,ban]
    | some y =>
      change (some x ≠ some y) ↔ (some x.val ≠ some y.val)
      simp only [ne_eq, Option.some.injEq]
      exact not_congr Subtype.ext_iff
  have pick : ∃ z : ↥P.verts, (z=u ∨ z=v) ∧ alive block z := by
    by_cases h : alive block u
    · exact ⟨u,Or.inl rfl,h⟩
    · refine ⟨v,Or.inr rfl,?_⟩
      unfold alive at h ⊢
      by_contra hv
      exact uv (Option.some.inj ((not_not.mp h).trans hv.symm))
  obtain ⟨port,hport,alivePort⟩ := pick
  refine ⟨⟨port,mem_univ _,alivePort⟩,?_⟩
  intro c localc x hx y hy
  let C (w : V) := if hw : w ∈ P.verts then c ⟨w,hw⟩ else c port
  have onP (z : ↥P.verts) : C z.val = c z := by simp [C,z.property]
  have same (z : ↥P.verts) (hz : z=u ∨ z=v) (az : alive block z) : c z = c port := by
    rcases hport with rfl|rfl <;> rcases hz with rfl|rfl
    · rfl
    · exact (localc none (mem_univ _) ⟨mem_univ _,alivePort⟩ ⟨mem_univ _,az⟩).symm
    · exact localc none (mem_univ _) ⟨mem_univ _,az⟩ ⟨mem_univ _,alivePort⟩
    · rfl
  have onR (w : V) (hw : w ∈ R.verts) (aw : alive ban w) : C w = c port := by
    by_cases hp : w ∈ P.verts
    · let z : ↥P.verts := ⟨w,hp⟩
      have mem : w ∈ ({a,b} : Finset V) := shared (mem_inter.mpr ⟨hp,hw⟩)
      have hz : z=u ∨ z=v := by
        rcases mem_insert.mp mem with f|f
        · exact Or.inl (Subtype.ext f)
        · exact Or.inr (Subtype.ext (mem_singleton.mp f))
      exact (onP z).trans (same z hz ((surv z).mpr aw))
    · simp [C,hp]
  have globalc : ∀ e, e ∈ P.edges ∪ R.edges →
      (G e).1 ∈ P.verts ∪ R.verts ∧ alive ban (G e).1 →
      (G e).2 ∈ P.verts ∪ R.verts ∧ alive ban (G e).2 → C (G e).1=C (G e).2 := by
    intro e he a1 a2
    rcases mem_union.mp he with hp|hr
    · let i : P.edges := ⟨e,hp⟩
      let z := (P.ends i).1
      let t := (P.ends i).2
      exact (onP z).trans ((localc (some i) (mem_univ _) ⟨mem_univ _,(surv z).mpr a1.2⟩
        ⟨mem_univ _,(surv t).mpr a2.2⟩).trans (onP t).symm)
    · exact (onR _ (R.inside _ hr).1 a1.2).trans (onR _ (R.inside _ hr).2 a2.2).symm
  exact (onP x).symm.trans (((hg ban).2 C globalc _ ⟨mem_union_left _ x.property,(surv x).mp hx.2⟩
    _ ⟨mem_union_left _ y.property,(surv y).mp hy.2⟩).trans (onP y))

end DistinctCycleLengths.Structure
