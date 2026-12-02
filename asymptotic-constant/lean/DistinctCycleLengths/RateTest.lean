module
public import DistinctCycleLengths.MeshCycleSpaceRank

/-! The rank test of Lemma 4.8 and its preservation by actual forest
contraction, subdivision and extraction of a cyclic block. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh
open Finset EarCount Subdivision BlockSplit
open scoped Classical

def RateTest {m n : ℕ} (G : Edges m n) (small count rankCut : ℝ) : Prop :=
  ((cycles G).card : ℝ) ≤ small ∨ ∀ {p : ℕ} (out : Fin p → ↥(cycles G)),
    Function.Injective out → (binaryRank (fun i => (out i).val) : ℝ) ≤ rankCut → (p:ℝ) < count

/-- Every family of distinct output cycles lifts with its cardinality and binary rank. -/
def CycleLifts {m n a b : ℕ} (G : Edges m n) (H : Edges a b) : Prop :=
  ∀ {p : ℕ} (out : Fin p → ↥(cycles G)), Function.Injective out →
    ∃ orig : Fin p → ↥(cycles H), Function.Injective orig ∧
      binaryRank (fun i => (orig i).val) = binaryRank (fun i => (out i).val)

theorem CycleLifts.trans {m n a b x y : ℕ} {G : Edges m n} {H : Edges a b}
    {J : Edges x y} (l : CycleLifts G H) (r : CycleLifts H J) : CycleLifts G J := by
  intro p f hi
  obtain ⟨g,hg,eq⟩ := l f hi
  obtain ⟨v,hv,eq'⟩ := r g hg
  exact ⟨v,hv,eq'.trans eq⟩

theorem CycleLifts.count_le {m n a b : ℕ} {G : Edges m n} {H : Edges a b}
    (l : CycleLifts G H) : (cycles G).card ≤ (cycles H).card := by
  let e := (cycles G).equivFin.symm
  obtain ⟨h,hi,_⟩ := l e e.injective
  simpa using Fintype.card_le_of_injective h hi

theorem CycleLifts.rateTest {m n a b : ℕ} {G : Edges m n} {H : Edges a b}
    (l : CycleLifts G H) {s c t : ℝ} (good : RateTest H s c t) : RateTest G s c t := by
  rcases good with small|all
  · exact .inl ((Nat.cast_le.mpr l.count_le).trans small)
  · right; intro p f hf hr
    obtain ⟨v,hv,eq⟩ := l f hf
    exact all v hv (by rwa [eq])

theorem encoded_lifts {m n : ℕ} (G : Edges m n) {A U} (h : Inside G A U) :
    CycleLifts (encoded G h) G := by
  intro p f hf
  let g (i : Fin p) : ↥(cycles G) := ⟨(f i).val.map (edgeEmbedding A),encoded_cycle _ h (f i).property⟩
  exact ⟨g,fun _ _ eq => hf (Subtype.ext (map_injective _ (congrArg Subtype.val eq))),
    embedding_rank _ _⟩

theorem rounded_lifts {m n : ℕ} (G : Edges m n) (F Z : Finset (Fin m))
    (ind : Independent G F) (sub : F ⊆ Z) (d : Fin (Fintype.card (PosEdges Z)) → ℕ) :
    CycleLifts (unitGraph (quotientCode G F Z) d) G := by
  intro p f hi
  obtain ⟨v,rank,recover⟩ := sample_cycle_rank G F Z ind sub d f
  refine ⟨v,?_,rank⟩
  intro a b eq
  apply hi
  apply (labelledCycleEquiv (quotientCode G F Z) d).symm.injective
  apply Subtype.ext
  apply map_injective ((Fintype.equivFin (PosEdges Z)).symm.toEmbedding.trans (Function.Embedding.subtype (· ∉ Z)))
  exact (recover a).symm.trans ((congrArg (fun s : ↥(cycles G) => s.val \ F) eq).trans (recover b))

theorem rate_sample_rows {m n k : ℕ} (G : Edges m n) (x : Fin m → ℕ)
    {s c t : ℝ} (test : RateTest G s c t) (hk : 0<k) (hn : 0<n) (hq : (cycles G).card ≤ k^2) :
    ∃ z : MeshBlock k → ℕ, (∀ b, 0 < z b → RateTest b.val.2.2 s c t) ∧
      (∀ j, load z j ≤ roundedSlot G x (j.val+1)) ∧
      2*k*(m+1-n) + edgeBill z ≤ (∑ e, x e) + 2*k*(rankBill z + roundedSlot G x 0) :=
  sample_rows_supported G x (fun H => RateTest H s c t) (fun F Z ind sub d {_ _} h =>
    CycleLifts.rateTest (CycleLifts.trans (encoded_lifts _ h) (rounded_lifts G F Z ind sub d)) test) hk hn hq

end DistinctCycleLengths.Mesh
