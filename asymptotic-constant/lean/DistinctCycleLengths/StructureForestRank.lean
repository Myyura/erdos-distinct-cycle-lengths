module
public import DistinctCycleLengths.StructureSeparators
public import DistinctCycleLengths.MeshForest

/-! A fixed ambient spanning forest bounds the rank of every edge-labelled
subgraph by the number of its edges outside that forest, even for subgraphs
with isolated vertices or several connected components. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.EarCount TwoTrees
open scoped Classical
variable {m n : ℕ} {G : Edges m n}

theorem rank_le_nonforest (P : Part G) {T : Finset (Fin m)} (ind : Independent G T) :
    P.rank ≤ ((P.edges \ T).card : ℤ) := by
  classical
  let := componentFintype P.ends
  let U (k : Components P.ends) := (univ : Finset ↥P.verts).filter (fun v => cl P.ends v = k)
  let F := (univ : Finset ↥P.edges).filter (fun e => e.val ∈ T)
  let L (k : Components P.ends) := F.filter (fun e => cl P.ends (P.ends e).1 = k)
  let VE := Function.Embedding.subtype (· ∈ P.verts)
  let EE := Function.Embedding.subtype (· ∈ P.edges)
  have fiber (k : Components P.ends) : (L k).card+1 ≤ (U k).card := by
    have ne : (U k).Nonempty := by
      induction k using Quot.inductionOn with
      | h v => exact ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨v,hv⟩ := ne
    let A := (L k).map EE
    let B := (U k).map VE
    have inc : A ⊆ T := by
      intro e he
      obtain ⟨z,hz,eq⟩ := mem_map.mp (show e ∈ (L k).map EE from he)
      exact eq ▸ (mem_filter.mp (mem_filter.mp hz).1).2
    have endpoint (e : ↥P.edges) (he : e ∈ L k) : (G e).1 ∈ B ∧ (G e).2 ∈ B := by
      have fst := (mem_filter.mp he).2
      have same : cl P.ends (P.ends e).1 = cl P.ends (P.ends e).2 := Quot.sound ⟨e,rfl,rfl⟩
      exact ⟨mem_map.mpr ⟨(P.ends e).1,mem_filter.mpr ⟨mem_univ _,fst⟩,rfl⟩,
        mem_map.mpr ⟨(P.ends e).2,mem_filter.mpr ⟨mem_univ _,same.symm.trans fst⟩,rfl⟩⟩
    have supported : support G A ⊆ B := by
      intro v hv
      rcases mem_union.mp hv with h|h
      · obtain ⟨e,he,rfl⟩ := mem_image.mp h
        obtain ⟨z,hz,eq⟩ := mem_map.mp (show e ∈ (L k).map EE from he)
        exact eq ▸ (endpoint z hz).1
      · obtain ⟨e,he,rfl⟩ := mem_image.mp h
        obtain ⟨z,hz,eq⟩ := mem_map.mp (show e ∈ (L k).map EE from he)
        exact eq ▸ (endpoint z hz).2
    have non : VE v ∈ B := mem_map_of_mem _ hv
    have hb := independent_card supported non (fun S hs => ind S (hs.trans inc))
    have pos := card_pos.mpr (show (U k).Nonempty from ⟨v,hv⟩)
    simp only [A,B,card_map] at hb
    omega
  have splitV : ∑ k,(U k).card = P.verts.card := by
    have h := sum_card_fiberwise_eq_card_filter (univ : Finset ↥P.verts) univ (cl P.ends)
    simpa [U] using h
  have splitE : ∑ k,(L k).card = F.card := by
    have h := sum_card_fiberwise_eq_card_filter F univ (fun e => cl P.ends (P.ends e).1)
    simpa [L] using h
  have F_eq : F.map EE = P.edges ∩ T := by
    ext e
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨e.property,(mem_filter.mp he).2⟩
    · intro h
      exact mem_map.mpr ⟨⟨e,(mem_inter.mp h).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp h).2⟩,rfl⟩
  have sz : F.card = (P.edges ∩ T).card := by rw [←F_eq,card_map]
  have b := sum_le_sum (s := univ) (fun k _ => fiber k)
  rw [sum_add_distrib,splitV,splitE,sz] at b
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at b
  have comp : P.cc = Fintype.card (Components P.ends) := Nat.card_eq_fintype_card
  have sp := card_sdiff_add_card_inter P.edges T
  unfold Part.rank
  omega

end DistinctCycleLengths.Structure
