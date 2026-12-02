module
public import DistinctCycleLengths.StructureOpeningAssembly
public import DistinctCycleLengths.MetricSpanningTrees

/-! Any actual cycle-preserving opening has total Euler rank at most the
connected source rank. Every output edge group outside a lifted forest
uses a distinct original chord. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.Subdivision Mesh.EarCount MetricTrees
open scoped Classical
variable {m n : ℕ} {G : Edges m n}

theorem RowOpening.rank_le (P : RowOpening G) (conn : spans G univ) : P.rowRank ≤ m+1-n := by
  classical
  obtain ⟨T,hT,_⟩ := exists_tree_subset G conn
  let inside (i : Fin P.rows) := univ.filter (fun e => P.group i e⊆T)
  let left (i) := (univ : Finset (Fin (P.edges i))) \ inside i
  have independent (i) : Independent (P.graph i) (inside i) := by
    intro s hs ev
    by_contra! ne
    obtain ⟨c,hc,sub⟩ := even_contains_cycle _ ev ne
    have source := (mem_cycles_iff _ _).mp (P.cycles i c hc)
    have inc : c.biUnion (P.group i)⊆T := by
      intro e he
      obtain ⟨b,hb,b0⟩ := mem_biUnion.mp he
      exact (mem_filter.mp (hs (sub hb))).2 b0
    exact source.1.1.ne_empty (tree_independent G hT _ inc (cycle_minimal source).2.1)
  have per (i) : P.edges i+1-P.verts i ≤ (left i).card := by
    obtain ⟨⟨v,_⟩,_⟩ := (cut_iff_vertex _ _).mp (P.connected i)
    have upper := independent_card (G:=P.graph i) (U:=univ) (subset_univ _) (mem_univ v) (independent i)
    have total := card_sdiff_add_card_eq_card (subset_univ (inside i))
    simp only [card_univ,Fintype.card_fin] at total upper
    have pos : 0<P.verts i := (Nat.zero_le v.val).trans_lt v.isLt
    dsimp only [left]; omega
  have missing (i) (e : ↥(left i)) : ∃ c∈P.group i e.val,c∉T := by
    have h := (mem_sdiff.mp e.property).2
    by_contra! yes
    exact h (mem_filter.mpr ⟨mem_univ _,yes⟩)
  let f (z : (i : Fin P.rows) × ↥(left i)) : ↥(univ\T) :=
    ⟨(missing z.1 z.2).choose,mem_sdiff.mpr ⟨mem_univ _,(missing z.1 z.2).choose_spec.2⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨i,e⟩ ⟨j,b⟩ eq
    have same : (⟨i,e.val⟩ : P.Label)=⟨j,b.val⟩ := by
      by_contra no
      have val : (missing i e).choose=(missing j b).choose := congrArg Subtype.val eq
      exact disjoint_left.mp (P.separate _ _ no) (missing i e).choose_spec.1
        (val.symm ▸ (missing j b).choose_spec.1)
    obtain rfl : i=j := congrArg Sigma.fst same
    exact congrArg (Sigma.mk i) (Subtype.ext (sigma_mk_injective (β:=fun j => Fin (P.edges j)) same))
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sigma,Fintype.card_coe,card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin] at count
  have answer := (sum_le_sum (s:=univ) (fun i _ => per i)).trans count
  have size := ((mem_trees G).mp hT).2
  exact answer.trans (by omega)

end DistinctCycleLengths.Structure
