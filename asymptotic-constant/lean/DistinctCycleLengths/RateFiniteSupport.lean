module
public import DistinctCycleLengths.RateSchedule

/-! Restricting a finite edge-indexed system to its actual label support
allows integer length labels without prescribing an ambient finite range. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset
open scoped Classical
noncomputable section
variable {E V J : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def support (ed : E → Finset V) := univ.biUnion ed
def supported (ed : E → Finset V) (e : E) : Finset ↥(support ed) :=
  univ.filter (fun v => v.val ∈ ed e)

omit [DecidableEq E] in
theorem supported_map (ed : E → Finset V) (e : E) :
    (supported ed e).map (Function.Embedding.subtype (· ∈ support ed)) = ed e := by
  ext v; constructor
  · rintro hv; obtain ⟨x,hx,rfl⟩ := mem_map.mp hv; exact (mem_filter.mp hx).2
  · intro hv
    have hs : v ∈ support ed := mem_biUnion.mpr ⟨e,mem_univ _,hv⟩
    exact mem_map.mpr ⟨⟨v,hs⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

omit [DecidableEq E] in
theorem supported_card (ed : E → Finset V) (e : E) : (supported ed e).card=(ed e).card := by
  rw [← supported_map ed e,card_map]

omit [DecidableEq E] in
theorem supported_inter (ed : E → Finset V) (e f : E) :
    (supported ed e ∩ supported ed f).card = (ed e ∩ ed f).card := by
  have eq := congrArg (fun s : Finset V => s ∩ ed f) (supported_map ed e)
  calc
    _ = ((supported ed e ∩ supported ed f).map (Function.Embedding.subtype (· ∈ support ed))).card := (card_map _).symm
    _ = _ := by rw [map_inter,supported_map,supported_map]

theorem matching_on_support (ed : E → Finset V) (initial : J → E → ℝ) (which : ℕ → J) (k : ℝ)
    {D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) (deg : (D:ℝ) ≤ k^6)
    (nonempty : ∀ e, (ed e).Nonempty) (rank : ∀ e, (ed e).card ≤ D)
    (positive : ∀ j e, 0 ≤ initial j e) (capacity : ∀ j v, load ed (initial j) v ≤ 1)
    (pair : ∀ j v x, v ≠ x → pairLoad ed (initial j) v x ≤ (k^72)⁻¹)
    (T : ℕ) (time : (T:ℝ) ≤ k^11)
    (overlap : ∀ i < T, ∃ c : ℝ, (k^10)⁻¹*i ≤ c ∧ ∀ e,
      (∑ f ∈ univ.filter (fun f => 2 ≤ (ed e∩ed f).card),
        initial (which i) f*Real.exp (c*((ed e∩ed f).card:ℝ))) ≤ (k^90)⁻¹)
    (score : E → ℝ) (hs : ∀ e, 0 ≤ score e) :
    ∃ M : Finset E, (M : Set E).Pairwise (fun e f => Disjoint (ed e) (ed f)) ∧
      (1-2/k^2)*(∑ i ∈ range T, (k^10)⁻¹*Real.exp (-(k^10)⁻¹)^i*(∑ e, score e*initial (which i) e)) ≤
      ∑ e ∈ M, score e := by
  let P : Process E ↥(support ed) J :=
    ⟨supported ed,initial,which,(k^10)⁻¹,(k^16)⁻¹,(k^72)⁻¹⟩
  have k0 : 0 < k := by linarith
  have H : P.Valid D := by
    refine ⟨by dsimp [P]; positivity,by dsimp [P]; positivity,by dsimp [P]; positivity,?_,?_,positive,?_,?_⟩
    · intro e; apply card_pos.mp; rw [show P.edge e = supported ed e from rfl,supported_card]; exact card_pos.mpr (nonempty e)
    · intro e; change ((supported ed e).card:ℝ) ≤ D; rw [supported_card]; exact_mod_cast rank e
    · intro j v; simpa [P,load,supported] using capacity j v.val
    · intro j v x ne; simpa [P,pairLoad,supported] using pair j v.val x.val (fun eq => ne (Subtype.ext eq))
  obtain ⟨M,matchM,bound⟩ := P.polynomial_matching H hk (by exact_mod_cast hD) deg rfl rfl rfl T time
    (fun i hi => by
      obtain ⟨c,hc,ov⟩ := overlap i hi
      refine ⟨c,hc,?_⟩; intro e
      simpa [P,Process.Overlap,overlaps,supported_inter] using ov e) score hs
  refine ⟨M,?_,bound⟩
  intro e he f hf ne
  by_contra bad
  obtain ⟨v,hv,hf'⟩ := not_disjoint_iff.mp bad
  have hsupp : v ∈ support ed := mem_biUnion.mpr ⟨e,mem_univ _,hv⟩
  exact (not_disjoint_iff.mpr ⟨⟨v,hsupp⟩,by simp [P,supported,hv],by simp [P,supported,hf']⟩)
    (matchM he hf ne)

end
end DistinctCycleLengths.RateRound
