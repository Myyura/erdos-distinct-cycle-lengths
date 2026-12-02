module

public import DistinctCycleLengths.CutoffPartForest
public import DistinctCycleLengths.StructureSeparators

/-! Components of an arbitrary edge-partition side, including isolated
vertices. Each fibre has an actual connected spanning graph on its own
vertex set and the fibres partition the original edge and vertex labels. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision BlockSplit Structure TwoTrees MetricTrees
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} {G : Edges m n} (P : Part G)
abbrev Component := Components P.ends
local instance fibreType : Fintype (Component P) := componentFintype P.ends

def fibreE (q : Component P) := P.edges.filter (fun e => ∃ he : e ∈ P.edges, cl P.ends (P.ends ⟨e,he⟩).1 = q)
def fibreV (q : Component P) := P.verts.filter (fun v => ∃ hv : v ∈ P.verts, cl P.ends ⟨v,hv⟩ = q)

theorem fibreV_iff (q : Component P) (v : Fin n) :
    v ∈ fibreV P q ↔ ∃ hv : v ∈ P.verts, cl P.ends ⟨v,hv⟩ = q := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨hv,eq⟩; exact mem_filter.mpr ⟨hv,⟨hv,eq⟩⟩

theorem fibreE_iff (q : Component P) (e : Fin m) :
    e ∈ fibreE P q ↔ ∃ he : e ∈ P.edges, cl P.ends (P.ends ⟨e,he⟩).1 = q := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨he,eq⟩; exact mem_filter.mpr ⟨he,⟨he,eq⟩⟩

theorem fibre_nonempty (q : Component P) : (fibreV P q).Nonempty := by
  induction q using Quot.inductionOn with
  | h v => exact ⟨v.val,(fibreV_iff P _ _).mpr ⟨v.property,rfl⟩⟩

theorem ends_same (e : ↥P.edges) : cl P.ends (P.ends e).1 = cl P.ends (P.ends e).2 :=
  Quot.sound ⟨e,rfl,rfl⟩

theorem fibre_inside (q : Component P) : Inside G (fibreE P q) (fibreV P q) := by
  intro e he
  obtain ⟨inP,cls⟩ := (fibreE_iff P q e).mp he
  exact ⟨(fibreV_iff P _ _).mpr ⟨_,cls⟩,(fibreV_iff P _ _).mpr ⟨_,(ends_same P ⟨e,inP⟩).symm.trans cls⟩⟩

theorem fibre_edges_disjoint {a b : Component P} (ne : a≠b) : Disjoint (fibreE P a) (fibreE P b) := by
  apply disjoint_left.mpr; intro e ha hb
  obtain ⟨_,ea⟩ := (fibreE_iff P _ _).mp ha
  obtain ⟨_,eb⟩ := (fibreE_iff P _ _).mp hb
  exact ne (ea.symm.trans eb)

theorem fibre_verts_disjoint {a b : Component P} (ne : a≠b) : Disjoint (fibreV P a) (fibreV P b) := by
  apply disjoint_left.mpr; intro v ha hb
  obtain ⟨_,va⟩ := (fibreV_iff P _ _).mp ha
  obtain ⟨_,vb⟩ := (fibreV_iff P _ _).mp hb
  exact ne (va.symm.trans vb)

theorem fibre_sizes :
    (∑ q : Component P, (fibreE P q).card) = P.edges.card ∧
    (∑ q : Component P, (fibreV P q).card) = P.verts.card := by
  have es : univ.biUnion (fibreE P) = P.edges := by
    ext e
    constructor
    · intro h; obtain ⟨q,_,eq⟩ := mem_biUnion.mp h; exact (mem_filter.mp eq).1
    · intro h; exact mem_biUnion.mpr ⟨_,mem_univ _,(fibreE_iff P _ _).mpr ⟨h,rfl⟩⟩
  have vs : univ.biUnion (fibreV P) = P.verts := by
    ext v
    constructor
    · intro h; obtain ⟨q,_,eq⟩ := mem_biUnion.mp h; exact (mem_filter.mp eq).1
    · intro h; exact mem_biUnion.mpr ⟨_,mem_univ _,(fibreV_iff P _ _).mpr ⟨h,rfl⟩⟩
  exact ⟨(card_biUnion (s:=univ) (fun _ _ _ _ ne => fibre_edges_disjoint P ne)).symm.trans (congrArg card es),
    (card_biUnion (s:=univ) (fun _ _ _ _ ne => fibre_verts_disjoint P ne)).symm.trans (congrArg card vs)⟩

theorem fibre_spans (q : Component P) : spans (encoded G (fibre_inside P q)) univ := by
  let U := fibreV P q
  let A := fibreE P q
  let g := restricted G (fibre_inside P q)
  suffices conn : VertexConnected g (fun _ => True) (fun _ => True) by
    have enc := (cut_relabel A.equivFin U.equivFin g univ).mpr (by simpa using conn)
    have full := (cut_iff_vertex _ _).mp enc
    simpa [spans,encoded,g,A,U] using full
  obtain ⟨v,hv⟩ := fibre_nonempty P q
  refine ⟨⟨⟨v,hv⟩,trivial⟩,?_⟩
  intro col agree u _ v _
  let ext (a : ↥P.verts) := if h : a.val ∈ U then col ⟨a.val,h⟩ else false
  have align (e : ↥P.edges) : ext (P.ends e).1 = ext (P.ends e).2 := by
    by_cases eq : cl P.ends (P.ends e).1 = q
    · have hE := (fibreE_iff P q e.val).mpr ⟨e.property,eq⟩
      have ia := (fibre_inside P q) e.val hE
      change (if h : (G e.val).1 ∈ U then col ⟨_,h⟩ else false) = (if h : (G e.val).2 ∈ U then col ⟨_,h⟩ else false)
      have va : (G e.val).1 ∈ U := ia.1
      have vb : (G e.val).2 ∈ U := ia.2
      simp only [va,vb,dite_true]
      exact agree ⟨e.val,hE⟩ trivial trivial trivial
    · have a : (G e.val).1 ∉ U := fun mem => eq (((fibreV_iff P _ _).mp mem).choose_spec)
      have b : (G e.val).2 ∉ U := fun mem => eq ((ends_same P e).trans (((fibreV_iff P _ _).mp mem).choose_spec))
      change (if h : (G e.val).1 ∈ U then col ⟨_,h⟩ else false) = (if h : (G e.val).2 ∈ U then col ⟨_,h⟩ else false)
      simp only [a,b,dite_false]
  let out : Component P → Bool := Quot.lift ext (by rintro _ _ ⟨e,rfl,rfl⟩; exact align e)
  obtain ⟨hu,cu⟩ := (fibreV_iff P q u.val).mp u.property
  obtain ⟨hv,cv⟩ := (fibreV_iff P q v.val).mp v.property
  have same := congrArg out (cu.trans cv.symm)
  change ext ⟨u.val,hu⟩ = ext ⟨v.val,hv⟩ at same
  have hU : u.val ∈ U := u.property
  have hV : v.val ∈ U := v.property
  simpa only [ext,hU,hV,dite_true] using same

end
end DistinctCycleLengths.Mesh.Cutoff
