module
public import DistinctCycleLengths.PackingGeomOutcomes

/-! # Choosing disjoint subdivisions at every large scale
Combine the finite geometric estimates and bounded-size hypergraph matching.
The cutoff L is fixed before invoking the matching theorem at scale Q.
-/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.PackingGeom
open Finset Mesh Filter PackingLabels
open HypergraphMatching (load)
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (m n : I → ℕ) (G : (i : I) → Edges (m i) (n i)) (u : I → ℝ)

private theorem small_quot (c : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ q : ℕ in atTop, c/(q:ℝ) ≤ δ := by
  filter_upwards [eventually_ge_atTop (⌈c/δ⌉₊+1)] with q hq
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  apply (div_le_iff₀ qp).mpr
  have hb : c/δ ≤ q := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  linarith only [(div_le_iff₀ hd).mp hb]

private theorem type_lower {Q L : ℕ} (hQ : 2≤Q) (hL : 0<L) (i : I) (hu : 0≤u i)
    {ε : ℝ} (hLerr : u i*m i/L ≤ ε/4)
    (hQerr : u i*(2*m i+(cycles (G i)).card^2)/Q ≤ ε/4) :
    (u i-ε/2)*Q ≤ load (acceptedWeight (B := L*Q) m n G u Q) (fun p => p.val.1=i) := by
  rw [type_load]
  have qp : 0<(Q:ℝ) := by positivity
  have lp : 0<(L:ℝ) := by positivity
  have survive := surviving_mass Q L (G i) hQ hL
  have r := mul_le_mul_of_nonneg_left survive hu
  have loss : u i - ε/2 ≤ u i * mass (theta Q) (fun x : Sample (m i) (L*Q) => good (G i) x) := by
    simp only [mul_sub,mul_one,mul_div_assoc'] at r
    linarith only [r,hLerr,hQerr]
  calc _ ≤ (u i * mass (theta Q) (fun x : Sample (m i) (L*Q) => good (G i) x))*Q := mul_le_mul_of_nonneg_right loss qp.le
       _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- For each fixed error, at every sufficiently large integer scale the selected
outcomes satisfy both type-count inequalities, the quadratic cost budget, and
pairwise disjoint natural cycle-length sets. -/
theorem select_subdivisions (hu : ∀ i, 0≤u i) (cyc : ∀ i, (cycles (G i)).Nonempty)
    (smooth : ∀ᶠ Q : ℕ in atTop, smoothed m n G u Q) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ Q : ℕ in atTop, ∃ (B : ℕ) (S : Finset (Outcomes m B)),
      Realizes m n G S u ε Q ∧ ∀ i,
        ((S.filter (fun p => p.1=i)).card : ℝ) ≤ u i*Q := by
  classical
  have dp : 0<ε/4 := by positivity
  have lp : ∀ᶠ L : ℕ in atTop, ∀ i, u i*(m i:ℝ)/L ≤ ε/4 :=
    eventually_all.mpr (fun i => small_quot _ dp)
  obtain ⟨L,hL,hLerr⟩ := ((eventually_ge_atTop 1).and lp).exists
  have eq : ∀ᶠ Q : ℕ in atTop, ∀ i, u i*(2*m i+(cycles (G i)).card^2)/Q ≤ ε/4 :=
    eventually_all.mpr (fun i => small_quot _ dp)
  let M := ∑ i,m i
  let c := fun i => (cycles (G i)).card
  let r := (∑ i, c i)+2
  let C := M*L
  let U := ⌈∑ i,u i⌉₊
  let β := ⌈∑ i,u i*(c i:ℝ)^2⌉₊
  have rr : 2≤r := by dsimp [r]; omega
  have select := select_asymptotically r U (C+1) C β rr (show 0<ε/2 by positivity)
  filter_upwards [select,smooth,eq,eventually_ge_atTop 2] with Q take smoothQ hQerr hQ
  let B := L*Q
  let K := C*Q
  let E := Accepted m n G B
  let w := acceptedWeight (B := B) m n G u Q
  let slots (p : E) := encodedSlots m n G K p.val
  let cost (p : E) : ℝ := bill m p.val
  have qp : 0<(Q:ℝ) := by positivity
  have thp : 0 ≤ theta Q := by unfold theta; positivity
  have th1 : theta Q ≤ 1 := (div_le_one qp).mpr (by exact_mod_cast (show 1≤Q by omega))
  have bnd (p : Outcomes m B) : bill m p ≤ K := by
    apply (bill_bound m p).trans
    have hm : m p.1 ≤ M := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    dsimp [K,C,B]; rw [mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  have mem (p : E) (z : Fin (K+1)) : z ∈ slots p ↔ hit (G p.val.1) p.val.2 z.val :=
    encoded_hit m n G K p.val (bnd _) z
  have hslots (p : E) : (slots p).Nonempty ∧ (slots p).card+1≤r := by
    refine ⟨((cyc p.val.1).image _).image _,?_⟩
    have h1 : (slots p).card ≤ (slotsNat m n G p.val).card := card_image_le
    have h2 : (slotsNat m n G p.val).card ≤ c p.val.1 := card_image_le
    have h3 : c p.val.1 ≤ ∑ i,c i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    dsimp [r]; omega
  have wt (p : E) : 0≤w p := mul_nonneg (mul_nonneg qp.le (hu _)) (weight_nonneg thp th1 _)
  have unit (z : Fin (K+1)) : load w (fun p => z ∈ slots p) ≤ 1 := by
    simp_rw [mem]
    rw [accepted_load m n G u Q (fun p => hit (G p.1) p.2 z.val)]
    exact length_load_nat m n G u Q hQ hu smoothQ _
  have pair (a b : Fin (K+1)) (ne : a ≠ b) :
      load w (fun p => a ∈ slots p ∧ b ∈ slots p) ≤ (β:ℝ)/Q := by
    simp_rw [mem]
    rw [accepted_load m n G u Q (fun p => hit (G p.1) p.2 a.val ∧ hit (G p.1) p.2 b.val)]
    exact (pair_load m n G u Q hQ hu (fun eq => ne (Fin.ext eq))).trans
      (div_le_div_of_nonneg_right (Nat.le_ceil _) qp.le)
  obtain ⟨S,separate,counts,fees⟩ := take (fun p : E => p.val.1) cost w slots wt (fun p =>
    ⟨Nat.cast_nonneg _, by change (bill m p.val : ℝ) ≤ (C:ℝ)*Q; exact_mod_cast bnd p.val⟩) hslots
    ((all_weight (B := B) m n G u Q hQ hu).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) qp.le))
    (by rw [Fintype.card_fin]; dsimp [K]; nlinarith) unit pair
  let incl : E ↪ Outcomes m B := Function.Embedding.subtype _
  let F := S.map incl
  have fq (i : I) : (F.filter (fun p => p.1=i)).card = (S.filter (fun p => p.val.1=i)).card := by
    simp only [F,filter_map,card_map]; rfl
  have promised (i : I) :
      (u i-ε)*Q ≤ ((F.filter (fun p => p.1=i)).card : ℝ) ∧
      ((F.filter (fun p => p.1=i)).card : ℝ) ≤ u i*Q := by
    rw [fq]
    obtain ⟨low,high⟩ := counts i
    have lo := type_lower m n G u hQ hL i (hu i) (hLerr i) (hQerr i)
    have up : load w (fun p => p.val.1=i) ≤ u i*Q := by
      rw [type_load,mul_comm (u i) Q]
      apply mul_le_of_le_one_right (mul_nonneg qp.le (hu i))
      apply le_trans (sum_le_univ_sum_of_nonneg (fun x => weight_nonneg thp th1 x))
      convert total_le_one thp th1 (Fin (m i)) B using 1
      congr!
    change load w (fun p => p.val.1=i)-ε/2*Q ≤ _ at low
    change (u i-ε/2)*Q ≤ load w (fun p => p.val.1=i) at lo
    exact ⟨by linarith only [low,lo],high.trans up⟩
  refine ⟨B,F,⟨?_,?_,fun i => (promised i).1,?_⟩,fun i => (promised i).2⟩
  · intro p hp; obtain ⟨e,_,rfl⟩ := mem_map.mp hp; exact e.property
  · intro p hp q hq ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
    have hab := separate ha hb (fun eq => ne (congrArg incl eq))
    apply disjoint_left.mpr
    intro t ht hu
    let v : Fin (K+1) := ⟨t,Nat.lt_succ_of_le ((slot_le_bill m n G ht).trans (bnd _))⟩
    exact disjoint_left.mp hab ((mem a v).mpr ((slots_hit m n G t).mp ht))
      ((mem b v).mpr ((slots_hit m n G t).mp hu))
  · have budget := expected_bill (B := B) m n G u Q hQ hu
    change (∑ p ∈ S,cost p) ≤ (∑ p : E, w p*cost p)+ε/2*(Q:ℝ)^2 at fees
    change (∑ p : E,w p*cost p) ≤ _ at budget
    change ((∑ p ∈ S.map incl, bill m p : ℕ) : ℝ) ≤ _
    rw [sum_map,Nat.cast_sum]
    change (∑ p ∈ S,cost p) ≤ _
    nlinarith only [fees,budget,mul_nonneg he.le (sq_nonneg (Q:ℝ))]

theorem selections_of_smoothed (hu : ∀ i, 0≤u i) (cyc : ∀ i, (cycles (G i)).Nonempty)
    (smooth : ∀ᶠ Q : ℕ in atTop, smoothed m n G u Q) : Selections m n G u := by
  intro ε he
  filter_upwards [select_subdivisions m n G u hu cyc smooth he] with Q ⟨B,S,h,_⟩
  exact ⟨B,S,h⟩

end DistinctCycleLengths.PackingGeom
