module
public import DistinctCycleLengths.V2KernelCatalogueReduction
public import DistinctCycleLengths.V2KernelDeletionCharacters
public import DistinctCycleLengths.RigidEdgePairs
public import DistinctCycleLengths.RigidSpokeCount

/-! Physical cycle weights and binary character constraints in Appendix C.
This module supplies the half-weight cap, the two port-parity comparisons
and the entropy score of a matched port class. -/

@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.EarCount Mesh.Subdivision RigidApex SimpleGraph
open scoped Classical symmDiff
noncomputable section

/-- Full odd loads for exactly the characters used in deletion averaging. -/
def fullCharacterLoad (d : KernelDiagram) (w : ↥(cycles d.graph) → ℝ) : Prop :=
  ∀ χ : Finset (Fin d.m) → ZMod 2, Character d.graph χ → NontrivialCharacter d.graph χ →
    1 ≤ ∑ c, if χ c.val ≠ 0 then w c else 0

private theorem edgeChar_add {m : ℕ} (S T : Finset (Fin m)) (e : Fin m) :
    chi (S ∆ T) e = chi S e + chi T e := by
  have two : (1:ZMod 2) + 1 = 0 := by decide
  by_cases es : e ∈ S <;> by_cases et : e ∈ T <;> simp [chi, mem_symmDiff, es, et, two]

/-- Two distinguishable edge coordinates bound the total weight of cycles
containing both edges. -/
theorem joint_load_le_half (d : KernelDiagram) (w : ↥(cycles d.graph) → ℝ)
    (unit : ∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1)
    (full : fullCharacterLoad d w) {e f : Fin d.m}
    (sep : ∃ S, Circulation d.graph S ∧ e ∈ S ∧ f ∉ S) :
    (∑ c, if e ∈ c.val ∧ f ∈ c.val then w c else 0) ≤ 1/2 := by
  obtain ⟨S, hs, hse, hsf⟩ := sep
  let χ := fun P : Finset (Fin d.m) => chi P e + chi P f
  have add : Character d.graph χ := by
    intro A B _ _
    simp only [χ, edgeChar_add]
    abel
  have odd := full χ add ⟨S, hs, by simp [χ, chi, hse, hsf]⟩
  have identity (c : ↥(cycles d.graph)) :
      (if χ c.val ≠ 0 then w c else 0) +
        2 * (if e ∈ c.val ∧ f ∈ c.val then w c else 0) =
      (if e ∈ c.val then w c else 0) + (if f ∈ c.val then w c else 0) := by
    have two : (1:ZMod 2) + 1 = 0 := by decide
    by_cases he : e ∈ c.val <;> by_cases hf : f ∈ c.val <;>
      simp [χ, chi, he, hf, two]
    ring
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun c _ => identity c
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, unit] at total
  linarith

/-- Recover the half cap on the given weights from separated edge coordinates. -/
theorem KernelDiagram.half_of_characters (d : KernelDiagram)
    (w : ↥(cycles d.graph) → ℝ) (nonneg : ∀ c, 0 ≤ w c)
    (unit : ∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1)
    (full : fullCharacterLoad d w)
    (edges : ∀ c : ↥(cycles d.graph), ∃ e ∈ c.val, ∃ f ∈ c.val,
      ∃ S, Circulation d.graph S ∧ e ∈ S ∧ f ∉ S)
    : ∀ c,w c≤1/2 := by
  intro c
  obtain ⟨e, he, f, hf, hsep⟩ := edges c
  apply le_trans _ (joint_load_le_half d w unit full hsep)
  have one := Finset.single_le_sum (f := fun P : ↥(cycles d.graph) =>
    if e ∈ P.val ∧ f ∈ P.val then w P else 0)
    (fun P _ => by split <;> simp [nonneg]) (Finset.mem_univ c)
  simpa [he, hf] using one

/-- Build the existing metric-facing witness directly from full character
loads. The edge separation premise holds on a 3-edge-connected graph:
after deleting the second edge, the first still lies on a cycle. -/
theorem KernelDiagram.entropyWeights_of_characters (d : KernelDiagram)
    (w : ↥(cycles d.graph) → ℝ) (nonneg : ∀ c, 0 ≤ w c)
    (unit : ∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1)
    (full : fullCharacterLoad d w)
    (edges : ∀ c : ↥(cycles d.graph), ∃ e ∈ c.val, ∃ f ∈ c.val,
      ∃ S, Circulation d.graph S ∧ e ∈ S ∧ f ∉ S)
    (score : (3398/1557 : ℝ) * (d.m - (d.n : ℝ) + 1) ≤ ∑ c, entropyValue (w c)) :
    d.hasEntropyWeights := by
  exact ⟨w,fun c => ⟨nonneg c,d.half_of_characters w nonneg unit full edges c⟩,unit,score⟩

/-- In a three-vertex-connected simple kernel every cycle meets a different
cycle. Indeed, each of its edges lies on at least two physical cycles. -/
theorem numberedKernel_meets_other {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rigid : VertexConnectivity H 3)
    (C : ↥(cycles (numberedKernel (ends H)).graph)) :
    ∃ P : ↥(cycles (numberedKernel (ends H)).graph), P ≠ C ∧
      ∃ e ∈ C.val, e ∈ P.val := by
  let d := numberedKernel (ends H)
  obtain ⟨L⟩ := numbered_represents (ends H)
  have CC : Circuit d.graph C.val := (circuit_iff).mpr ((mem_cycles_iff ..).mp C.property)
  obtain ⟨e, he⟩ := CC.1
  let v := (L.edge e).val.out.1
  obtain ⟨i, hi⟩ := realize_spoke H (L.edge e) (Sym2.out_fst_mem (L.edge e).val)
  have count := degree_marked_lower H rigid v i
  have deg := degree_lower H rigid v
  rw [← hi] at count
  have many : 1 < (markedCycles H (L.edge e)).card := by
    have positive : 0 < (Deleted H v).edgeFinset.card+1-Fintype.card (Off v)+1 := by omega
    exact (show 1 < H.degree v - 1 by omega).trans_le ((Nat.le_mul_of_pos_right _ positive).trans count)
  obtain ⟨T, ht, diff⟩ := Finset.exists_mem_ne many (C.val.map L.edge.toEmbedding)
  obtain ⟨hac, het⟩ := mem_filter.mp ht
  have TC := (abstract_circuit_iff (ends H) T).mpr (mem_filter.mp hac).2
  let S := T.map L.edge.symm.toEmbedding
  have SC : Circuit d.graph S := L.symm.circuit T TC
  let P : ↥(cycles d.graph) := ⟨S, (mem_cycles_iff ..).mpr (circuit_iff.mp SC)⟩
  refine ⟨P, ?_, e, he, ?_⟩
  · intro eq
    have h : S = C.val := congrArg Subtype.val eq
    apply diff
    rw [← h]
    ext f
    simp [S]
  · change e ∈ T.map L.edge.symm.toEmbedding
    exact mem_map.mpr ⟨L.edge e, het, L.edge.symm_apply_apply e⟩

/-- On the irreducible simple kernels of Corollary 7.2 the half cap is
a consequence of the full character constraints and unit edge loads. -/
theorem numberedKernel_half_of_characters {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rigid : VertexConnectivity H 3)
    (w : ↥(cycles (numberedKernel (ends H)).graph) → ℝ) (pos : ∀ c, 0 ≤ w c)
    (unit : ∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1)
    (full : fullCharacterLoad (numberedKernel (ends H)) w)
    : ∀ c,w c≤1/2 := by
  apply KernelDiagram.half_of_characters _ w pos unit full
  intro C
  obtain ⟨P, ne, e, he, ep⟩ := numberedKernel_meets_other H rigid C
  have CC := (circuit_iff).mpr ((mem_cycles_iff ..).mp C.property)
  have PC := (circuit_iff).mpr ((mem_cycles_iff ..).mp P.property)
  have not_sub : ¬ C.val ⊆ P.val := by
    intro sub
    rcases PC.2.2 _ sub CC.2.1 with empty|eq
    · exact CC.1.ne_empty empty
    · exact ne (Subtype.ext eq.symm)
  obtain ⟨f, hf, fp⟩ := Finset.not_subset.mp not_sub
  exact ⟨e, he, f, hf, P.val, PC.2.1, ep, fp⟩

theorem numberedKernel_entropyWeights_of_characters {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rigid : VertexConnectivity H 3)
    (w : ↥(cycles (numberedKernel (ends H)).graph) → ℝ) (pos : ∀ c, 0 ≤ w c)
    (unit : ∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1)
    (full : fullCharacterLoad (numberedKernel (ends H)) w)
    (score : (3398/1557 : ℝ) * ((numberedKernel (ends H)).m -
      ((numberedKernel (ends H)).n : ℝ) + 1) ≤ ∑ c, entropyValue (w c)) :
    (numberedKernel (ends H)).hasEntropyWeights := by
  exact ⟨w,fun c => ⟨pos c,numberedKernel_half_of_characters H rigid w pos unit full c⟩,unit,score⟩

/-- Conditional probability of odd parity when two independent classes
with odd probabilities p and q are glued. -/
def xorProbability (p q : ℝ) := (1-q)*p + q*(1-p)

private theorem xorProbability_comm (p q : ℝ) : xorProbability p q = xorProbability q p := by
  unfold xorProbability; ring

/-- The two nonzero twists of an internal character give both endpoint
inequalities. Averaging them with the parity of the opposite side pays
the two-sum. -/
theorem twoSum_character_load {u p q : ℝ} (keep : 1 ≤ u+p)
    (flip : 1 ≤ u+(1-p)) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ u + xorProbability p q := by
  have h₀ := mul_le_mul_of_nonneg_left keep (sub_nonneg.mpr hq.2)
  have h₁ := mul_le_mul_of_nonneg_left flip hq.1
  unfold xorProbability
  nlinarith only [h₀,h₁]

/-- All four boundary-character twists of a three-port cut are nonzero
on a factor carrying a non-boundary character. The three port classes
each have mass 1/2. -/
def allThreePortTwists (u : ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∀ h : Fin 3 → Bool, Bool.xor (Bool.xor (h 0) (h 1)) (h 2) = false →
    1 ≤ u + (∑ j, if h j then 1 - p j else p j) / 2

private theorem threePort_conditional {u : ℝ} {p : Fin 3 → ℝ}
    (twists : allThreePortTwists u p) (j : Fin 3) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ u + (1 + xorProbability (p j) q)/2 := by
  have a := twists ![false,false,false] (by decide)
  have b := twists ![false,true,true] (by decide)
  have c := twists ![true,false,true] (by decide)
  have d := twists ![true,true,false] (by decide)
  simp [Fin.sum_univ_three] at a b c d
  have keep : 1 ≤ u + (1+p j)/2 := by fin_cases j <;> dsimp <;> linarith
  have flip : 1 ≤ u + (2-p j)/2 := by fin_cases j <;> dsimp <;> linarith
  have h₀ := mul_le_mul_of_nonneg_left keep (sub_nonneg.mpr hq.2)
  have h₁ := mul_le_mul_of_nonneg_left flip hq.1
  unfold xorProbability
  nlinarith only [h₀,h₁]

/-- Both factors have a nonzero restriction to their internal cycle space.
Their internal odd masses plus the three independent paired loads pay one. -/
theorem threeSum_character_load {u v : ℝ} {p q : Fin 3 → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0:ℝ) 1)
    (left : allThreePortTwists u p) (right : allThreePortTwists v q) :
    1 ≤ u + v + (∑ j, xorProbability (p j) (q j))/2 := by
  have per (j : Fin 3) : 1 ≤ u + v + xorProbability (p j) (q j) := by
    have L := threePort_conditional left j (hq j)
    have R := threePort_conditional right j (hp j)
    rw [xorProbability_comm] at R
    linarith
  have third : 0 ≤ xorProbability (p 2) (q 2) := by
    unfold xorProbability
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hq 2).2) (hp 2).1)
      (mul_nonneg (hq 2).1 (sub_nonneg.mpr (hp 2).2))
  rw [Fin.sum_univ_three]
  linarith only [per 0, per 1, third]

/-- Normalized odd mass of a port class on which a boundary character is constant. -/
def boundaryPortMass (b : Bool) : ℝ := if b then 1 else 0

/-- The second factor has a boundary character. Its prescribed port parities
select a single twist of the first factor. -/
theorem threeSum_one_boundary {u : ℝ} {p : Fin 3 → ℝ} (twists : allThreePortTwists u p)
    (b : Fin 3 → Bool) (even : Bool.xor (Bool.xor (b 0) (b 1)) (b 2) = false) :
    1 ≤ u + (∑ j, xorProbability (p j) (boundaryPortMass (b j)))/2 := by
  have item (j : Fin 3) :
      xorProbability (p j) (boundaryPortMass (b j)) = if b j then 1 - p j else p j := by
    cases b j <;> simp [xorProbability, boundaryPortMass]
  simpa only [item] using twists b even

/-- If the first factor has the boundary character, reverse the two
arguments of the independent parity comparison. -/
theorem threeSum_one_boundary_left {u : ℝ} {p : Fin 3 → ℝ} (twists : allThreePortTwists u p)
    (b : Fin 3 → Bool) (even : Bool.xor (Bool.xor (b 0) (b 1)) (b 2) = false) :
    1 ≤ u + (∑ j, xorProbability (boundaryPortMass (b j)) (p j))/2 := by
  simpa only [fun j => xorProbability_comm (p j) (boundaryPortMass (b j))] using
    threeSum_one_boundary twists b even

/-- Distinct even boundary restrictions disagree on exactly two port
classes of mass one half. Equal restrictions cancel on every glued cycle. -/
theorem threeSum_distinct_boundaries (b c : Fin 3 → Bool)
    (be : Bool.xor (Bool.xor (b 0) (b 1)) (b 2) = false)
    (ce : Bool.xor (Bool.xor (c 0) (c 1)) (c 2) = false) (different : b ≠ c) :
    (∑ j, xorProbability (boundaryPortMass (b j)) (boundaryPortMass (c j)))/2 = 1 := by
  have table : ∀ a b c x y z : Bool,
      Bool.xor (Bool.xor a b) c = false → Bool.xor (Bool.xor x y) z = false →
      ¬(a = x ∧ b = y ∧ c = z) →
      ((if a = x then 0 else 1) + (if b = y then 0 else 1) + (if c = z then 0 else 1) : ℕ) = 2 := by
    decide
  have not_all : ¬(b 0 = c 0 ∧ b 1 = c 1 ∧ b 2 = c 2) := by
    rintro ⟨h₀,h₁,h₂⟩
    apply different
    funext i
    fin_cases i <;> assumption
  have count : (∑ j, if b j = c j then 0 else 1 : ℕ) = 2 := by
    rw [Fin.sum_univ_three]
    exact table _ _ _ _ _ _ be ce not_all
  have item (j : Fin 3) : xorProbability (boundaryPortMass (b j)) (boundaryPortMass (c j)) =
      ((if b j = c j then 0 else 1 : ℕ) : ℝ) := by
    cases b j <;> cases c j <;> simp [boundaryPortMass, xorProbability]
  simp_rw [item]
  rw [← Nat.cast_sum, count]
  norm_num

/-- Equal restrictions of a common boundary character have zero odd mass
on the three crossing classes. -/
theorem threeSum_equal_boundaries (b : Fin 3 → Bool) :
    (∑ j, xorProbability (boundaryPortMass (b j)) (boundaryPortMass (b j)))/2 = 0 := by
  have item (j : Fin 3) : xorProbability (boundaryPortMass (b j)) (boundaryPortMass (b j)) = 0 := by
    cases b j <;> simp [boundaryPortMass, xorProbability]
  simp [item]

/-- The crossing contribution is computed from the actual finite families,
pairing members of one common port class with weights pᵢ qⱼ / t. -/
theorem portClass_odd_load {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : I → Bool) (b : J → Bool) {t : ℝ}
    (ht : 0 < t) (hp : ∑ i, p i = t) (hq : ∑ j, q j = t) :
    (∑ i, ∑ j, if a i ≠ b j then p i * q j / t else 0) =
      t * xorProbability ((∑ i, if a i then p i else 0)/t)
        ((∑ j, if b j then q j else 0)/t) := by
  let x (i) : ℝ := if a i then p i else 0
  let y (j) : ℝ := if b j then q j else 0
  have item (i j) : (if a i ≠ b j then p i * q j / t else 0) =
      (x i*(q j-y j) + (p i-x i)*y j)/t := by
    cases ha : a i <;> cases hb : b j <;> simp [x,y,ha,hb]
  simp_rw [item]
  simp_rw [← sum_div, sum_add_distrib, ← mul_sum, sum_sub_distrib, hq, ← sum_mul,
    sum_sub_distrib, hp]
  change _ = t * xorProbability ((∑ i, x i) / t) ((∑ j, y j) / t)
  unfold xorProbability
  field_simp

/-- Exact entropy balance for independent pairings in one common port class
of total mass t. Rows of zero weight are included. -/
theorem portClass_entropy {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) {t : ℝ} (ht : 0 < t)
    (hp : ∑ i, p i = t) (hq : ∑ j, q j = t) :
    ∑ i, ∑ j, entropyValue (p i * q j / t) =
      (∑ i, entropyValue (p i)) + (∑ j, entropyValue (q j)) - entropyValue t := by
  let k := (8/3-kappa) - kappa * Real.log t / Real.log 2
  have item (x y : ℝ) : entropyValue (x*y/t) =
      y/t*entropyValue x + x/t*entropyValue y - x/t*y*k := by
    by_cases hx : x = 0
    · simp [hx, entropyValue]
    by_cases hy : y = 0
    · simp [hy, entropyValue]
    unfold entropyValue
    rw [Real.log_div (mul_ne_zero hx hy) ht.ne', Real.log_mul hx hy]
    dsimp [k]
    ring
  have row (i : I) : ∑ j, entropyValue (p i*q j/t) =
      entropyValue (p i) + (p i/t)*(∑ j, entropyValue (q j)) - (p i/t*t)*k := by
    simp_rw [item]
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_mul, ← mul_sum,
      ← sum_div, hq, div_self ht.ne', one_mul]
  have cancel (i : I) : p i / t * t = p i := div_mul_cancel₀ _ ht.ne'
  simp_rw [row, cancel]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_div, hp,
    div_self ht.ne', one_mul]
  congr 1
  unfold entropyValue
  dsimp [k]
  ring

end
end DistinctCycleLengths.V2.TwoState.Hull
