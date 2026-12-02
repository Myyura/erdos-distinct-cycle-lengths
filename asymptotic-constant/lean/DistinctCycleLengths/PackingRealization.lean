module
public import DistinctCycleLengths.PackedGraphs
public import DistinctCycleLengths.PackingGeomEvents
public import DistinctCycleLengths.Propagation
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Pass from a matching of actual subdivisions to every sufficiently large
vertex order. Pieces joined by bridges have independent cycle spectra. -/
@[expose] public section
namespace DistinctCycleLengths.PackingGeom
open SimpleGraph Mesh Mesh.Subdivision Finset Filter
open scoped Topology Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (m n : I → ℕ) (G : ∀ i, Edges (m i) (n i))

abbrev Outcomes (B : ℕ) := (i : I) × Sample (m i) B

def slotsNat {B : ℕ} (p : Outcomes m B) : Finset ℕ := (cycles (G p.1)).image (cycleLen p.2)
def bill {B : ℕ} (p : Outcomes m B) := ∑ e, len p.2 e

def Realizes {B : ℕ} (S : Finset (Outcomes m B)) (u : I → ℝ) (ε : ℝ) (Q : ℕ) :=
  (∀ p ∈ S, good (G p.1) p.2) ∧
  Set.Pairwise (↑S : Set (Outcomes m B)) (fun p q => Disjoint (slotsNat m n G p) (slotsNat m n G q)) ∧
  (∀ i, (u i-ε)*Q ≤ ((S.filter (fun p => p.1 = i)).card : ℝ)) ∧
  ((∑ p ∈ S, bill m p : ℕ) : ℝ) ≤ ((∑ i, u i * (m i : ℝ)) + ε)*Q^2

def Selections (u : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop, ∃ (B : ℕ) (S : Finset (Outcomes m B)), Realizes m n G S u ε Q

omit [Fintype I] [DecidableEq I] in
private theorem realize_one {B} (p : Outcomes m B) (conn : connectedOn (G p.1) univ univ = true)
    (rpos : 0 < m p.1+1-n p.1) (h : good (G p.1) p.2) :
    ∃ A : Piece, A.n ≤ bill m p ∧ rank A.graph = m p.1+1-n p.1 ∧ A.lengths ⊆ ↑(slotsNat m n G p) := by
  let d := fun e => (p.2 e).val
  obtain ⟨A,hn,he,hr,hs⟩ := subdivided_piece (G p.1) conn d
      (fun e => by have hh := h.1 e; change 3 ≤ d e+1 at hh; omega) h.2
  refine ⟨A,?_,hr,hs⟩
  change A.n ≤ ∑ e, (d e+1)
  rw [hn,sum_add_distrib]
  simp
  omega

theorem budget_of_selection (conn : ∀ i, connectedOn (G i) univ univ = true)
    (rpos : ∀ i, 0 < m i+1-n i) {u : I → ℝ} {ε : ℝ} {Q B : ℕ}
    {S : Finset (Outcomes m B)} (h : Realizes m n G S u ε Q)
    {l v : ℝ} (hQ : 0 < Q) (hl : 0 < l)
    (lo : l ≤ ∑ i, (u i-ε)*((m i+1-n i : ℕ) : ℝ))
    (up : (∑ i,u i*m i)+ε ≤ v^2) : PackedAt l v Q := by
  obtain ⟨goodS,sep,counts,cost⟩ := h
  let typ (s : ↥S) := s.val.1
  let r (i : I) := m i+1-n i
  have group (i : I) : (∑ p ∈ S.filter (fun p => p.1 = i), (r p.1 : ℝ)) =
      ((S.filter (fun p => p.1 = i)).card : ℝ) * r i := by
    calc _ = ∑ _p ∈ S.filter (fun p => p.1=i), (r i : ℝ) :=
            sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
         _ = _ := by simp [nsmul_eq_mul]
  have bound : l*(Q:ℝ) ≤ ∑ p ∈ S, (r p.1 : ℝ) := by
    calc _ ≤ (∑ i,(u i-ε)*r i)*Q := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg Q)
         _ = ∑ i, ((u i-ε)*Q)*r i := by rw [sum_mul]; apply sum_congr rfl; intros; ring
         _ ≤ ∑ i, ((S.filter (fun p => p.1=i)).card : ℝ)*r i :=
            sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (counts i) (Nat.cast_nonneg _))
         _ = _ := by simp_rw [← group]; exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  have ne : S.Nonempty := by
    by_contra! hz
    rw [hz] at bound
    simp only [sum_empty] at bound
    exact (mul_pos hl (Nat.cast_pos.mpr hQ)).not_ge bound
  choose piece info using fun s : ↥S => realize_one m n G s.val (conn _) (rpos _) (goodS _ s.property)
  have sep' : Set.Pairwise (↑(univ : Finset ↥S) : Set ↥S)
      (fun a b => Disjoint (piece a).lengths (piece b).lengths) := by
    intro a _ b _ hab
    have dis := sep a.property b.property (fun eq => hab (Subtype.ext eq))
    exact (Finset.disjoint_coe.mpr dis).mono (info a).2.2 (info b).2.2
  obtain ⟨w,hw⟩ := ne
  let : Nonempty ↥S := ⟨⟨w,hw⟩⟩
  obtain ⟨A,hN,hR,_⟩ := Piece.assemble piece univ univ_nonempty sep'
  refine ⟨A.n,A.graph,A.connected,A.distinct,?_,?_⟩
  · have H : A.n ≤ ∑ p ∈ S, bill m p := by
      rw [hN,← sum_coe_sort S (bill m)]
      exact sum_le_sum (fun i _ => (info i).1)
    have T := (Nat.cast_le.mpr H : (A.n : ℝ) ≤ (∑ p ∈ S, bill m p : ℕ))
    rw [mul_pow]
    exact T.trans (cost.trans (mul_le_mul_of_nonneg_right up (sq_nonneg _)))
  · have eq : rank A.graph = ∑ p ∈ S, r p.1 := by
      rw [hR,← sum_coe_sort S (fun p => r p.1)]
      exact sum_congr rfl (fun p _ => (info p).2.1)
    simpa only [eq,Nat.cast_sum] using bound


/-- The lower-limit conclusion of the packing lemma from its subdivision
conclusion, including the conversion to every prescribed vertex order. -/
theorem eventual_surplus_of_selections {u : I → ℝ} (conn : ∀ i, connectedOn (G i) univ univ = true)
    (rpos : ∀ i, 0 < m i+1-n i) (sel : Selections m n G u)
    (hR : 0 < ∑ i, u i*((m i+1-n i : ℕ) : ℝ)) (hM : 0 < ∑ i, u i*(m i : ℝ)) {a : ℝ}
    (ha : a < (∑ i, u i*((m i+1-n i : ℕ) : ℝ)) / Real.sqrt (∑ i, u i*(m i : ℝ))) :
    ∀ᶠ j : ℕ in atTop, a < surplus j := by
  let R := ∑ i, u i*((m i+1-n i : ℕ) : ℝ)
  let M := ∑ i,u i*(m i : ℝ)
  let B := ∑ i, ((m i+1-n i : ℕ) : ℝ)
  let l (δ : ℝ) := R-δ*B
  let v (δ : ℝ) := Real.sqrt (M+δ)
  have hc : ContinuousAt (fun δ => l δ / v δ) 0 := by
    dsimp [l,v]
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa only [add_zero] using (Real.sqrt_pos.mpr hM).ne'
  have hre : l 0/v 0 = R/Real.sqrt M := by simp [l,v]
  have limit := (hc.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
  rw [hre] at limit
  have low : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < l δ := by
    have lc : ContinuousAt l 0 := by dsimp [l]; fun_prop
    have t := lc.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
    exact t.eventually_const_lt (by simpa [l] using hR)
  obtain ⟨δ,ab,hl,hδ⟩ := (((limit.eventually_const_lt ha).and (low.and self_mem_nhdsWithin))).exists
  have hδ : 0 < δ := hδ
  have hv : 0 < v δ := Real.sqrt_pos.mpr (add_pos hM hδ)
  apply eventual_lower_of_packed hl.le hv _ ab
  filter_upwards [sel δ hδ,eventually_gt_atTop 0] with Q hSel hQ
  obtain ⟨bs,S,hS⟩ := hSel
  apply budget_of_selection m n G conn rpos hS hQ hl
  · exact le_of_eq (by simp [l,R,B,sub_mul,sum_sub_distrib,mul_sum])
  · exact le_of_eq (Real.sq_sqrt (add_pos hM hδ).le).symm

theorem coefficient_of_selections {u : I → ℝ} (conn : ∀ i, connectedOn (G i) univ univ = true)
    (rpos : ∀ i, 0 < m i+1-n i) (sel : Selections m n G u)
    (hR : 0 < ∑ i,u i*((m i+1-n i : ℕ):ℝ)) (hM : 0 < ∑ i,u i*(m i:ℝ)) :
    (∑ i,u i*((m i+1-n i : ℕ):ℝ))/Real.sqrt (∑ i,u i*(m i:ℝ)) ≤ sharpCoefficient := by
  by_contra! bad
  obtain ⟨a,ha,hb⟩ := exists_between bad
  obtain ⟨q,hq,hq'⟩ := ((eventual_surplus_of_selections m n G conn rpos sel hR hM hb).and
    (eventually_surplus_lt ha)).exists
  exact (lt_asymm hq hq')

end DistinctCycleLengths.PackingGeom
