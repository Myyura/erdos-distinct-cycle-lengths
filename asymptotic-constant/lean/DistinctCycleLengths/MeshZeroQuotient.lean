module

public import DistinctCycleLengths.MeshZeroForest
public import DistinctCycleLengths.MeshSubdivisionBlock
public import DistinctCycleLengths.TwoTreesZero

/-! Vertex and edge budgets of the actual quotient after zero-edge removal. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision TwoTrees
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} (G : Edges m n) (F Z : Finset (Fin m))

abbrev ForestComponents := Components (fun e : ↥F => G e.val)

noncomputable instance componentsFinite : Fintype (ForestComponents G F) :=
  componentFintype (fun e : ↥F => G e.val)

/-- An independent F-edge set reduces the number of vertices by at least |F|. -/
theorem contracted_vertices (ind : Independent G F) :
    Fintype.card (ForestComponents G F) + F.card ≤ n := by
  let q := cl (fun e : ↥F => G e.val)
  let cut (c : ForestComponents G F) := F.filter (fun e => q (G e).1 = c)
  let verts (c : ForestComponents G F) := univ.filter (fun v => q v = c)
  have bill (c : ForestComponents G F) : 1 + (cut c).card ≤ (verts c).card := by
    obtain ⟨v,h⟩ : ∃ v, q v = c := Quot.inductionOn c (fun u => ⟨u,rfl⟩)
    have hv : v ∈ verts c := mem_filter.mpr ⟨mem_univ _,h⟩
    have sub : support G (cut c) ⊆ verts c := by
      intro w hw
      rcases mem_union.mp hw with hw|hw <;> obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
      · obtain ⟨ef,hq⟩ := mem_filter.mp he
        have eq : q (G e).1 = q (G e).2 := Quot.sound ⟨⟨e,ef⟩,rfl,rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,eq ▸ hq⟩
    have hcard := independent_card sub hv (fun S hs ev => ind S (hs.trans (filter_subset ..)) ev)
    have := card_pos.mpr ⟨v,hv⟩
    omega
  have sum := sum_le_sum (s := univ) (fun c _ => bill c)
  have sumcut : ∑ c, (cut c).card = F.card := by
    simpa [cut] using sum_fiberwise F (fun e => q (G e).1) (fun _ => (1:ℕ))
  have sumverts : ∑ c, (verts c).card = n := by
    simpa [verts] using sum_fiberwise univ q (fun _ => (1:ℕ))
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,sumcut,sumverts] using sum

def positiveQuotient : {e : Fin m // e ∉ Z} → ForestComponents G F × ForestComponents G F :=
  fun e => shrink G F e.val

theorem quotient_rank_budget (ind : Independent G F) (hf : F ⊆ Z) :
    m+1-n ≤ (Fintype.card {e : Fin m // e ∉ Z}+1-Fintype.card (ForestComponents G F)) +
      (Z \ F).card := by
  have := contracted_vertices G F ind
  rw [Fintype.card_subtype_compl (fun e : Fin m => e ∈ Z),Fintype.card_fin,Fintype.card_coe,
    card_sdiff_of_subset hf]
  have h₁ := card_le_univ Z
  have h₂ := card_le_card hf
  simp only [Fintype.card_fin] at h₁
  omega

theorem quotient_connected (hg : VertexConnected G (fun _ => True) (fun _ => True))
    (fund : ∀ e ∈ Z \ F, ∃ C ∈ cycles G, C \ F = {e} ∧ C ⊆ Z) :
    VertexConnected (positiveQuotient G F Z) (fun _ => True) (fun _ => True) := by
  let q := cl (fun e : ↥F => G e.val)
  have same (e) (he : e ∈ Z) : q (G e).1 = q (G e).2 := by
    by_cases h : e ∈ F
    · exact Quot.sound ⟨⟨e,h⟩,rfl,rfl⟩
    · obtain ⟨C,hc,eq,-⟩ := fund e (mem_sdiff.mpr ⟨he,h⟩)
      have ev := drop_after_shrink G F C (circulation_iff.mpr
        (cycle_minimal ((mem_cycles_iff G C).mp hc)).2.1)
      rw [eq] at ev
      by_contra hn
      have p := ev (fun a => if a = q (G e).1 then 1 else 0)
      simp [moment,shrink,onEnds,q,Ne.symm hn] at p
  obtain ⟨v,-⟩ := hg.1
  refine ⟨⟨q v,trivial⟩,?_⟩
  intro c align a _ b _
  induction a using Quot.inductionOn with | _ a
  induction b using Quot.inductionOn with | _ b
  exact hg.2 (fun x => c (q x)) (fun e _ _ _ => by
    by_cases hz : e ∈ Z
    · exact congrArg c (same e hz)
    · exact align ⟨e,hz⟩ trivial trivial trivial) a trivial b trivial

end
end DistinctCycleLengths.Mesh.EarCount
