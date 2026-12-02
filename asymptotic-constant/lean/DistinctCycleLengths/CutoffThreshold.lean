module

public import DistinctCycleLengths.CutoffSmallRank
public import DistinctCycleLengths.CutoffTransition

/-! Repeated balanced cuts inside one dyadic interval (Lemma 4.7).
The sole structural input is the single balanced partition. All recursion
is on actual subblocks of the original edge-labelled graph. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset BlockSplit
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n)

/-- Block-level form of Lemma 4.3: after partitioning the edges and
splitting the sides into their cyclic blocks, each rank is at most 2b/3. -/
structure BalancedRule (c : ℝ) where
  split : Piece G → Finset (Piece G)
  separate : ∀ p, Separate G (split p)
  subset : ∀ p, ∀ q ∈ split p, edges G q ⊆ edges G p
  smaller : ∀ p, 3 ≤ pieceRank G p → ∀ q ∈ split p, 3*pieceRank G q ≤ 2*pieceRank G p
  loss : ∀ p, 3 ≤ pieceRank G p → (pieceRank G p:ℝ) -
    c*(pieceCycles G p).card/(pieceRank G p:ℝ)^2 ≤ ∑ q ∈ split p, (pieceRank G q:ℝ)

def allowance (T b : ℝ) := if T ≤ b then 2/T^2-1/b^2 else 0

theorem allowance_bounds {T b : ℝ} (tp : 0 < T) : 0 ≤ allowance T b ∧ allowance T b ≤ 2/T^2 := by
  unfold allowance
  split
  · rename_i tall
    have sq := pow_le_pow_left₀ tp.le tall 2
    have cmp := one_div_le_one_div_of_le (sq_pos_of_pos tp) sq
    have z : 0 ≤ 1/b^2 := by positivity
    simp only [div_eq_mul_inv,one_mul] at *
    constructor <;> linarith
  · exact ⟨le_rfl,by positivity⟩

theorem allowance_step {T b a : ℝ} (tp : 0 < T) (tall : T ≤ b) (shrink : 3*a ≤ 2*b) :
    1/b^2 + allowance T a ≤ allowance T b := by
  have bp := lt_of_lt_of_le tp tall
  unfold allowance
  simp only [tall,ite_true]
  split
  · rename_i high
    have ap := lt_of_lt_of_le tp high
    have d : 2*a^2 ≤ b^2 := by nlinarith [mul_nonneg (show 0≤2*b+3*a by positivity) (sub_nonneg.mpr shrink),sq_nonneg a]
    have frac : 2/b^2 ≤ 1/a^2 := by
      apply (div_le_div_iff₀ (sq_pos_of_pos bp) (sq_pos_of_pos ap)).mpr
      linarith
    simp only [div_eq_mul_inv,one_mul] at *
    linarith
  · have sq := pow_le_pow_left₀ tp.le tall 2
    have hh := one_div_le_one_div_of_le (sq_pos_of_pos tp) sq
    simp only [div_eq_mul_inv,one_mul] at *
    linarith

theorem gather_separate (P : Finset (Piece G)) (sep : Separate G P) (f : Piece G → Finset (Piece G))
    (localSep : ∀ p ∈ P, Separate G (f p)) (inc : ∀ p ∈ P, ∀ q ∈ f p, edges G q ⊆ edges G p) :
    Separate G (P.biUnion f) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (f p) (f q) := by
  have cross {p q a b} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) (ha : a ∈ f p) (hb : b ∈ f q) :
      Disjoint (edges G a) (edges G b) := (sep p hp q hq ne).mono (inc p hp a ha) (inc q hq b hb)
  constructor
  · intro a ha b hb ne
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
    obtain ⟨q,hq,hb⟩ := mem_biUnion.mp hb
    by_cases h : p=q
    · subst q; exact localSep p hp a ha b hb ne
    · exact cross hp hq h ha hb
  · intro p hp q hq ne
    exact disjoint_left.mpr fun a ha hb => a.property.1.ne_empty (disjoint_self.mp (cross hp hq ne ha hb))

variable {c : ℝ} (rule : BalancedRule G c) (k : ℕ) (T : ℝ)

def high (p : Piece G) := active G k p ∧ T ≤ (pieceRank G p:ℝ)
def refineAt : ℕ → Piece G → Finset (Piece G)
  | 0,p => {p}
  | fuel+1,p => if high G k T p then (rule.split p).biUnion (refineAt fuel) else {p}

theorem refineAt_spec (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : 0 < T) (fuel : ℕ) (p : Piece G)
    (available : pieceRank G p ≤ fuel) :
    let Q := refineAt G rule k T fuel p
    Separate G Q ∧ (∀ q ∈ Q, edges G q ⊆ edges G p ∧ ¬high G k T q ∧ (active G k q → active G k p)) ∧
      (pieceRank G p:ℝ) - c*(pieceCycles G p).card*allowance T (pieceRank G p) ≤ ∑ q ∈ Q, (pieceRank G q:ℝ) := by
  induction fuel generalizing p with
  | zero =>
    have notHigh : ¬high G k T p := fun h => by have := active_rank_three G p k hk h.1; omega
    have nn := mul_nonneg (mul_nonneg cn (Nat.cast_nonneg (pieceCycles G p).card)) (allowance_bounds (b:=(pieceRank G p:ℝ)) tp).1
    simpa [refineAt,Separate,notHigh] using nn
  | succ fuel ih =>
    by_cases yes : high G k T p
    · have three := active_rank_three G p k hk yes.1
      let S := rule.split p
      let f := refineAt G rule k T fuel
      have descend (q) (hq : q ∈ S) := ih q (show pieceRank G q ≤ fuel by have := rule.smaller p three q hq; omega)
      have combined := gather_separate G S (rule.separate p) f (fun q hq => (descend q hq).1)
        (fun q hq a ha => ((descend q hq).2.1 a ha).1)
      simp only [refineAt,yes,ite_true]
      refine ⟨combined.1,?_,?_⟩
      · intro b hb
        obtain ⟨q,hq,hb⟩ := mem_biUnion.mp hb
        have child := (descend q hq).2.1 b hb
        exact ⟨child.1.trans (rule.subset p q hq),child.2.1,fun _ => yes.1⟩
      · change _ ≤ ∑ a ∈ S.biUnion f,_
        rw [sum_biUnion (fun a ha b hb ne => combined.2 a ha b hb ne)]
        let b : ℝ := pieceRank G p
        let per : ℝ := allowance T b-1/b^2
        have perNonneg : 0 ≤ per := by
          have h := allowance_step (a:=0) tp yes.2 (by simp)
          have z : allowance T 0 = 0 := by simp [allowance,not_le.mpr tp]
          rw [z,add_zero] at h
          exact sub_nonneg.mpr h
        have fees (a) (ha : a ∈ S) : allowance T (pieceRank G a) ≤ per := by
          have step := allowance_step tp yes.2 (show 3*(pieceRank G a:ℝ) ≤ 2*(pieceRank G p:ℝ) by exact_mod_cast rule.smaller p three a ha)
          dsimp [per,b]; linarith
        have count : (∑ a ∈ S, ((pieceCycles G a).card:ℝ)) ≤ ((pieceCycles G p).card:ℝ) := by
          exact_mod_cast cycle_resources G (rule.separate p) (rule.subset p)
        have totalFee : ∑ a ∈ S, c*(pieceCycles G a).card*allowance T (pieceRank G a) ≤
            c*(pieceCycles G p).card*per := by
          calc
            _ ≤ ∑ a ∈ S, c*((pieceCycles G a).card:ℝ)*per := sum_le_sum fun a h => mul_le_mul_of_nonneg_left (fees a h) (by positivity)
            _ = c*(∑ a ∈ S, ((pieceCycles G a).card:ℝ))*per := by rw [mul_sum,sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count cn) perNonneg
        have lowers := sum_le_sum (s:=S) (fun q hq => (descend q hq).2.2)
        rw [sum_sub_distrib] at lowers
        have split := rule.loss p three
        change b - c*(pieceCycles G p).card/b^2 ≤ ∑ q ∈ S, (pieceRank G q:ℝ) at split
        change b-c*(pieceCycles G p).card*allowance T b ≤ _
        change (∑ q ∈ S, (pieceRank G q:ℝ)) - (∑ q ∈ S,c*((pieceCycles G q).card:ℝ)*allowance T (pieceRank G q)) ≤
          ∑ q ∈ S, ∑ a ∈ f q,(pieceRank G a:ℝ) at lowers
        dsimp only [per] at totalFee
        rw [mul_sub,mul_one_div] at totalFee
        linarith only [split,totalFee,lowers]
    · have nn := mul_nonneg (mul_nonneg cn (Nat.cast_nonneg (pieceCycles G p).card)) (allowance_bounds (b:=(pieceRank G p:ℝ)) tp).1
      simpa [refineAt,yes,Separate] using nn

end
end DistinctCycleLengths.Mesh.Cutoff
