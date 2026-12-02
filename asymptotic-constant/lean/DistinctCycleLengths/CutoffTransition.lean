module

public import DistinctCycleLengths.CutoffBlocks

/-! One deletion step. A block already below the cycle cutoff stays
frozen. Otherwise failed edges are deleted, the remainder is decomposed,
and negative-profit pieces are discarded. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision BlockSplit
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} (G : Edges m n) (k : ℕ) (w : Fin m → ℝ)

def profit (p : Piece G) : ℝ := 2 * (pieceRank G p:ℝ) - pieceCost G w p
def active (p : Piece G) := k^2 < (pieceCycles G p).card
def live (P : Finset (Piece G)) := P.filter (fun p => 0 ≤ profit G w p)

/-- Creating children from an arbitrary nonempty vertex set, including
the root where the incoming graph need not be a block. -/
def create (A : Finset (Fin m)) (U : Finset (Fin n)) (endpoints : Inside G A U) (ne : U.Nonempty) :=
  live G w (decomposeSet G A U endpoints ne)

theorem create_spec (wpos : ∀ e, 0 ≤ w e) (A U) (h : Inside G A U) (ne : U.Nonempty) :
    Separate G (create G w A U h ne) ∧ (∀ p ∈ create G w A U h ne, edges G p ⊆ A ∧ 0 ≤ profit G w p) ∧
      2*((A.card+1-U.card : ℕ):ℝ)-(∑ e ∈ A,w e) ≤ ∑ p ∈ create G w A U h ne, profit G w p := by
  let P := decomposeSet G A U h ne
  obtain ⟨sep,inc,rank⟩ := decomposition_bounds G A U h ne
  have cost := cost_bound G P sep A inc w wpos
  refine ⟨fun p hp q hq => sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1,
    fun p hp => ⟨inc _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩,?_⟩
  have cmp : (∑ p ∈ P, profit G w p) ≤ ∑ p ∈ create G w A U h ne, profit G w p := by
    change _ ≤ ∑ p ∈ P.filter _,_
    rw [sum_filter]
    exact sum_le_sum fun p _ => by split <;> linarith
  apply le_trans _ cmp
  simp only [profit,sum_sub_distrib,← mul_sum]
  have r : ((A.card+1-U.card:ℕ):ℝ) ≤ ∑ p ∈ P, (pieceRank G p:ℝ) := by exact_mod_cast rank
  linarith

def surviving (p : Piece G) (x : Fin m → Bool) := (edges G p).filter (fun e => x e=true)
def child (p : Piece G) (x : Fin m → Bool) : Finset (Piece G) :=
  if active G k p then create G w (surviving G p x) (verts G p)
    (fun e he => p.property.2.1 e (mem_filter.mp he).1)
    ⟨(G p.property.1.choose).1,(p.property.2.1 _ p.property.1.choose_spec).1⟩ else {p}

def failed (p : Piece G) (x : Fin m → Bool) : ℕ :=
  if active G k p then ((edges G p).filter (fun e => x e=false)).card else 0

theorem child_spec (wpos : ∀ e, 0 ≤ w e) (p : Piece G) (good : 0 ≤ profit G w p) (x : Fin m → Bool) :
    Separate G (child G k w p x) ∧
    (∀ q ∈ child G k w p x, edges G q ⊆ edges G p ∧ 0 ≤ profit G w q ∧
      (active G k q → active G k p ∧ ∀ e ∈ edges G q, x e=true)) ∧
    profit G w p - 2*(failed G k p x : ℝ) ≤ ∑ q ∈ child G k w p x, profit G w q := by
  by_cases act : active G k p
  · simp only [child,act,ite_true,failed]
    obtain ⟨sep,sub,lower⟩ := create_spec G w wpos (surviving G p x) (verts G p) _ _
    refine ⟨sep,fun q hq => ⟨(sub q hq).1.trans (filter_subset ..),(sub q hq).2,
      fun _ => ⟨trivial,fun e he => (mem_filter.mp ((sub q hq).1 he)).2⟩⟩,?_⟩
    apply le_trans _ lower
    have split := card_filter_add_card_filter_not (s := edges G p) (fun e => x e=true)
    have card : (surviving G p x).card + ((edges G p).filter (fun e => x e=false)).card = (edges G p).card := by
      simpa [surviving] using split
    have rank : pieceRank G p ≤ ((surviving G p x).card+1-(verts G p).card) +
        ((edges G p).filter (fun e => x e=false)).card := by unfold pieceRank; omega
    have cost : ∑ e ∈ surviving G p x, w e ≤ pieceCost G w p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun e _ _ => wpos e)
    have r : (pieceRank G p:ℝ) ≤ (((surviving G p x).card+1-(verts G p).card:ℕ):ℝ) +
        (((edges G p).filter (fun e => x e=false)).card:ℝ) := by exact_mod_cast rank
    unfold profit; linarith
  · simp [child,failed,act,Separate,good]

def step (P : Finset (Piece G)) (x : Fin m → Bool) := P.biUnion (fun p => child G k w p x)

private theorem child_disjoint (wpos : ∀ e, 0 ≤ w e) {P : Finset (Piece G)} (sep : Separate G P)
    (good : ∀ p ∈ P, 0 ≤ profit G w p) (x : Fin m → Bool) {p q} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) :
    Disjoint (child G k w p x) (child G k w q x) := disjoint_left.mpr fun a ha hb => by
  have left := ((child_spec G k w wpos p (good p hp) x).2.1 a ha).1
  have right := ((child_spec G k w wpos q (good q hq) x).2.1 a hb).1
  exact a.property.1.ne_empty (disjoint_self.mp ((sep p hp q hq ne).mono left right))

theorem step_spec (wpos : ∀ e, 0 ≤ w e) {P : Finset (Piece G)} (sep : Separate G P)
    (good : ∀ p ∈ P, 0 ≤ profit G w p) (x : Fin m → Bool) :
    Separate G (step G k w P x) ∧ (∀ q ∈ step G k w P x, 0 ≤ profit G w q) ∧
    (∑ p ∈ P, profit G w p) - 2*∑ p ∈ P, (failed G k p x:ℝ) ≤ ∑ q ∈ step G k w P x, profit G w q := by
  have spec {p} (hp : p ∈ P) := child_spec G k w wpos p (good p hp) x
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb ne
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
    obtain ⟨q,hq,hb⟩ := mem_biUnion.mp hb
    by_cases eq : p=q
    · subst q; exact (spec hp).1 a ha b hb ne
    · exact (sep p hp q hq eq).mono ((spec hp).2.1 a ha).1 ((spec hq).2.1 b hb).1
  · intro q hq; obtain ⟨p,hp,ha⟩ := mem_biUnion.mp hq; exact ((spec hp).2.1 _ ha).2.1
  · rw [step,sum_biUnion (fun p hp q hq ne => child_disjoint G k w wpos sep good x hp hq ne),
      mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun p hp => (spec hp).2.2

end
end DistinctCycleLengths.Mesh.Cutoff
