module

public import DistinctCycleLengths.PackingGeomCapacity

/-! # Probability and cost estimates for the packing lemma

At scale Q the law on lengths 1 through LQ is a finite subprobability.
The additional rejection rule leaves only simple subdivisions with
distinct cycle lengths. We keep the constants explicit in the fixed
edge count and cycle count of each input graph.
-/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.PackingGeom
open Finset Mesh Mesh.Subdivision
open scoped Classical

variable {m n B : ℕ} {θ : ℝ}

private theorem occurrence_nonempty {G : Edges m n} (s : Occ G) : s.val.Nonempty :=
  ((cycleSet_iff G s.val).mp (mem_filter.mp s.property).2).1.1

/-- Grouping the kernel by the original number of edges gives the paper's
smoothed-slot expression with its original cycle multiplicities. -/
theorem grouped_kernel (G : Edges m n) (θ : ℝ) (k : ℕ) :
    (∑ s : Occ G, slotKernel θ k (s.val.card-1)) =
      ∑ j ∈ range (k+1), (cycleCount G (j+1) : ℝ)*slotKernel θ k j := by
  classical
  let col (s : Occ G) := s.val.card-1
  let K (j : ℕ) := slotKernel θ k j
  have pos (s : Occ G) := (occurrence_nonempty s).card_pos
  have count (j : ℕ) : (univ.filter (fun s : Occ G => col s = j)).card = cycleCount G (j+1) := by
    have iff (s : Occ G) : col s = j ↔ s.val.card = j+1 := by dsimp [col]; have := pos s; omega
    simp only [iff]
    rw [Finset.card_eq_sum_ones, sum_filter, sum_coe_sort (cycles G) (fun s => if s.card = j+1 then (1:ℕ) else 0)]
    simp [cycleCount]
  have per (j : ℕ) : ∑ s : Occ G with col s = j, K (col s) = (cycleCount G (j+1):ℝ)*K j := by
    rw [← count,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun s hs => congrArg K (mem_filter.mp hs).2)
  change (∑ s : Occ G, K (col s)) = ∑ j ∈ range (k+1), _ * K j
  simp_rw [← per]
  rw [sum_fiberwise_eq_sum_filter]
  symm
  apply sum_subset (filter_subset ..)
  intro s _ hs
  have h : k < col s := by simpa using hs
  simp [K,slotKernel,Nat.choose_eq_zero_of_lt h]

theorem hit_bound (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (G : Edges m n) (k : ℕ) :
    mass θ (fun x : Sample m B => good G x ∧ hit G x (k+1)) ≤
      ∑ j ∈ range (k+1), (cycleCount G (j+1):ℝ) * slotKernel θ k j := by
  rw [← grouped_kernel]
  refine (mass_mono h0 h1 (fun x (hx : good G x ∧ hit G x (k+1)) => hx.2)).trans ?_
  refine (mass_union h0 h1 (fun s : Occ G => fun x : Sample m B => cycleLen x s.val = k+1)).trans ?_
  apply sum_le_sum
  intro s _
  simpa using (length_slot (B := B) h0 h1 s.val (occurrence_nonempty s) (Nat.succ_pos k))

variable {J : Type*} [Fintype J] (m n : J → ℕ) (G : (i : J) → Edges (m i) (n i))
variable (u : J → ℝ) (Q L : ℕ)
abbrev theta (Q : ℕ) : ℝ := 1/(Q:ℝ)

def smoothed : Prop := ∀ k, (∑ i, u i * ∑ j ∈ range (k+1),
    (cycleCount (G i) (j+1):ℝ)*slotKernel (theta Q) k j) ≤ theta Q

omit [Fintype J] in
private theorem theta_pos (hQ : 2 ≤ Q) : 0 < theta Q := by unfold theta; positivity
omit [Fintype J] in
private theorem theta_le_one (hQ : 2 ≤ Q) : theta Q ≤ 1 := by
  unfold theta; have : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  exact div_le_one_of_le₀ this (by positivity)

include u in
theorem length_load (hQ : 2 ≤ Q) (hu : ∀ i, 0 ≤ u i) (hs : smoothed m n G u Q) (k : ℕ) :
    (∑ i, (Q:ℝ) * u i * mass (theta Q) (fun x : Sample (m i) B =>
      good (G i) x ∧ hit (G i) x (k+1))) ≤ 1 := by
  have p := theta_pos Q hQ
  have h := sum_le_sum (s := (univ : Finset J)) (fun i _ =>
    mul_le_mul_of_nonneg_left (hit_bound (B := B) p.le (theta_le_one Q hQ) (G i) k) (hu i))
  simp only [mul_assoc,← mul_sum]
  have fact := mul_le_mul_of_nonneg_left (h.trans (hs k)) (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  exact fact.trans_eq (by field_simp [theta,show (Q:ℝ) ≠ 0 by positivity])

theorem no_zero_slot {m n B : ℕ} (G : Edges m n) (x : Sample m B) : ¬hit G x 0 := by
  rintro ⟨s,hs⟩
  obtain ⟨e,he⟩ := occurrence_nonempty s
  have h : len x e ≤ cycleLen x s.val :=
    single_le_sum (fun _ _ => Nat.zero_le _) he
  rw [hs] at h; unfold len at h; omega

theorem length_load_nat (hQ : 2 ≤ Q) (hu : ∀ i, 0 ≤ u i) (hs : smoothed m n G u Q) (t : ℕ) :
    (∑ i, (Q:ℝ) * u i * mass (theta Q) (fun x : Sample (m i) B =>
      good (G i) x ∧ hit (G i) x t)) ≤ 1 := by
  cases t with
  | zero => simp [mass,no_zero_slot]
  | succ k => exact length_load m n G u Q hQ hu hs k

theorem smoothed_of_slots (hQ : 2 ≤ Q)
    (hs : ∀ j, (∑ i, u i*(cycleCount (G i) (j+1):ℝ)) ≤ 1) : smoothed m n G u Q := by
  intro k
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  exact smoothed_capacity (theta_pos Q hQ).le (theta_le_one Q hQ) k _ hs

theorem pair_load (hQ : 2 ≤ Q) (hu : ∀ i, 0 ≤ u i) {s t : ℕ} (ne : s ≠ t) :
    (∑ i, (Q:ℝ) * u i * mass (theta Q) (fun x : Sample (m i) B =>
      good (G i) x ∧ hit (G i) x s ∧ hit (G i) x t)) ≤
      (∑ i, u i*(cycles (G i)).card^2)/Q := by
  have hp := theta_pos Q hQ
  have h1 := theta_le_one Q hQ
  have per (i : J) := (mass_mono (B := B) hp.le h1
    (fun x (hx : good (G i) x ∧ hit (G i) x s ∧ hit (G i) x t) => hx.2)).trans
    (codegree_mass hp.le h1 (G i) ne)
  have qall : (Q:ℝ) * (theta Q)^2 = 1/Q := by field_simp [theta,show (Q:ℝ) ≠ 0 by positivity]
  calc _ ≤ ∑ i, (Q:ℝ)*u i*((cycles (G i)).card^2*(theta Q)^2) :=
         sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (per i) (mul_nonneg (Nat.cast_nonneg _) (hu i)))
       _ = _ := by
         rw [div_eq_mul_inv,sum_mul]
         apply sum_congr rfl; intro i _
         calc _ = u i * (cycles (G i)).card^2 * ((Q:ℝ)*(theta Q)^2) := by ring
              _ = _ := by rw [qall,one_div]

theorem cost_load (hQ : 2 ≤ Q) (hu : ∀ i, 0 ≤ u i) :
    (∑ i, (Q:ℝ)*u i * ∑ x : Sample (m i) B with good (G i) x,
      weight (theta Q) x * (∑ e, len x e : ℕ)) ≤
      (∑ i, u i*(m i:ℝ))*Q^2 := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (good_cost (B := B) (G i) (theta_pos Q hQ) (theta_le_one Q hQ))
    (mul_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q) (hu i))
  exact h.trans_eq (by simp [theta]; ring)

omit [Fintype J] in
theorem surviving_mass {m n : ℕ} (G : Edges m n) (hQ : 2≤Q) (hL : 0<L) :
    1-(m:ℝ)/L-(2*m+(cycles G).card^2)/Q ≤
      mass (theta Q) (fun x : Sample m (L*Q) => good G x) := by
  have p := theta_pos Q hQ
  have h1 := theta_le_one Q hQ
  have qb : 0<Q := by omega
  have tail := tail_bound h1 p (Nat.mul_pos hL qb)
  have scale : ((L*Q:ℕ):ℝ)*theta Q = L := by
    push_cast; field_simp [theta,show (Q:ℝ) ≠ 0 by positivity]
  rw [scale] at tail
  apply le_trans _ (good_lower (B := L*Q) p.le h1 G)
  have h := mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  dsimp [theta]; simp only [div_eq_mul_inv,one_mul] at *; linarith

end DistinctCycleLengths.PackingGeom
