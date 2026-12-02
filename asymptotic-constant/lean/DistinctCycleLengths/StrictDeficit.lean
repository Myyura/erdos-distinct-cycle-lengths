module
public import DistinctCycleLengths.SubdivisionPacking
public import DistinctCycleLengths.MeshLoopBlock
public import Mathlib.Algebra.BigOperators.Fin

/-! Augment the length slots of a genuine simple extremizer with the unused
lengths one and two. This proves strict positivity of the deficit at every order. -/
@[expose] public section
namespace DistinctCycleLengths
open Finset SimpleGraph Mesh Mesh.Subdivision PackingGeom
open scoped Classical

theorem labels_cycle_card {n : ℕ} (H : SimpleGraph (Fin n)) {c}
    (hc : c ∈ cycles (labelsOf H)) :
    ∃ v, ∃ p : H.Walk v v, p.IsCycle ∧ p.length = c.card := by
  obtain ⟨hl,hi⟩ := labels_simple H
  have mem := image_cycle_walk _ hl hi hc
  rw [labels_model] at mem
  obtain ⟨v,p,hp,eq⟩ := (mem_cycleSets _).mp mem
  refine ⟨v,p,hp,?_⟩
  simpa only [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges,
    card_image_of_injective _ hi] using congrArg card eq

private def pairEdges : Edges 2 2 := fun _ => (0,1)
private theorem pairCount (j : ℕ) : cycleCount pairEdges (j+1) = if j=1 then 1 else 0 := by
  have hp : cycles pairEdges = {univ} := by decide
  simp [cycleCount,hp,filter_singleton]
  split <;> simp_all

private inductive AugPart | seed | loop | pair
  deriving DecidableEq

private instance : Fintype AugPart where
  elems := {.seed,.loop,.pair}
  complete i := by cases i <;> decide

private theorem sum_aug (f : AugPart → ℝ) :
    (∑ i,f i) = f .seed + f .loop + f .pair := by
  have e : (univ : Finset AugPart) = {.seed,.loop,.pair} := by decide
  simp [e,add_assoc]

private theorem augmented {n : ℕ} (H : SimpleGraph (Fin n)) (conn : H.Connected)
    (legal : DistinctLengths H) (positive : 0 < rank H) :
    ((rank H : ℝ)+2)/Real.sqrt ((edgeCount H:ℝ)+3) ≤ sharpCoefficient := by
  let m : AugPart → ℕ | .seed => edgeCount H | .loop => 1 | .pair => 2
  let v : AugPart → ℕ | .seed => n | .loop => 1 | .pair => 2
  let G : (i : AugPart) → Edges (m i) (v i)
    | .seed => labelsOf H | .loop => loopEdges | .pair => pairEdges
  let u := fun (_ : AugPart) => (1:ℝ)
  have hc (i) : connectedOn (G i) univ univ = true := by
    cases i
    · exact labels_connected conn
    · exact (by decide : connectedOn loopEdges univ univ = true)
    · exact (by decide : connectedOn pairEdges univ univ = true)
  have hr (i) : 0 < m i+1-v i := by
    cases i
    · exact positive
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
  have raw (j : ℕ) : (∑ i, u i*(cycleCount (G i) (j+1) : ℝ)) ≤ 1 := by
    have short (lt : j+1<3) : cycleCount (labelsOf H) (j+1) = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro c h
      obtain ⟨v,p,hp,plen⟩ := labels_cycle_card H (mem_filter.mp h).1
      have := hp.three_le_length
      have := (mem_filter.mp h).2
      omega
    rw [sum_aug]
    change 1*(cycleCount (labelsOf H) (j+1):ℝ) + 1*(cycleCount loopEdges (j+1):ℝ) +
      1*(cycleCount pairEdges (j+1):ℝ) ≤ 1
    rw [count_loop,pairCount]
    by_cases h : j=0
    · subst j; simp [short (by decide)]
    by_cases h' : j=1
    · subst j; simp [short (by decide)]
    · simpa [h,h'] using (show (cycleCount (labelsOf H) (j+1) : ℝ) ≤ 1 by
        exact_mod_cast count_le_one_of_inj _ (labels_distinct legal) (j+1))
  have Hs := packingCriterion m v G u (fun i => (cycles_nonempty_iff_rank _ (hc i)).mpr (hr i))
    (fun _ => zero_le_one) (smoothed_of_raw m v G u raw)
  have R : (∑ i, u i*((m i+1-v i:ℕ):ℝ)) = rank H + 2 := by
    rw [sum_aug]; simp [m,v,u,rank]; ring
  have M : (∑ i, u i*(m i:ℝ)) = edgeCount H + 3 := by
    rw [sum_aug]; simp [m,u]; ring
  have h := coefficient_of_selections m v G hc hr Hs (by rw [R]; positivity) (by rw [M]; positivity)
  rwa [R,M] at h

/-- Theorem 1.2, the strict inequality for every positive integer order. -/
theorem strict_prescribed_order (n : ℕ) (hn : 1 ≤ n) : 0 < Paper.deficit n := by
  unfold Paper.deficit
  by_cases he : extremalEdges n ≤ n
  · have hC : 0 < sharpCoefficient*Real.sqrt n := mul_pos ((Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans_le sqrt_two_le_coefficient) (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    linarith only [(Nat.cast_le.mpr he : (extremalEdges n : ℝ) ≤ n),hC]
  let := Fin.pos_iff_nonempty.mp (show 0<n by omega)
  obtain ⟨H,hd,hm⟩ := extremal_attained n
  have hc := extremal_connected hd hm
  have pos : 0<rank H := by unfold rank; omega
  have budget := augmented H hc hd pos
  have sq := (div_le_iff₀ (Real.sqrt_pos.mpr (show (0:ℝ)<edgeCount H+3 by positivity))).mp budget
  have bound := pow_le_pow_left₀ (show (0:ℝ) ≤ rank H+2 by positivity) sq 2
  rw [mul_pow,Real.sq_sqrt (by positivity),rank_eq_of_connected hc,hm] at bound
  apply sub_pos.mpr
  apply strict_of_augmented_bound hn
  convert bound using 2
  ring

end DistinctCycleLengths
