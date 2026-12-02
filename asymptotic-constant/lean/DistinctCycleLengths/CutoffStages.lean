module

public import DistinctCycleLengths.CutoffInterval
public import DistinctCycleLengths.CutoffSchedule

/-! Variable-threshold cutoff histories. The initial interval is clock-only.
Later intervals start by refining the current large blocks. Newly frozen
pieces keep their edges and never enter a later deletion. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision MeasureTheory
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) {c : ℝ} (rule : BalancedRule G c) (k : ℕ)
    (T : ℕ → ℝ) (hn : 0<n) (w : Fin m → ℝ)

def prepare (i : ℕ) (P : Finset (Piece G)) := if i=0 then P else intervalStart G rule k (T i) w P
def stageState : (i : ℕ) → History m i → Finset (Piece G)
  | 0,_ => root G hn w
  | i+1,h => step G k w (prepare G rule k T w i (stageState i (Fin.tail h))) (h 0)

def valid {i : ℕ} (h : History m i) (P : Finset (Piece G)) :=
  Separate G P ∧ (∀ p ∈ P, 0 ≤ profit G w p) ∧
    ∀ p ∈ P, active G k p → ∀ e ∈ edges G p, ∀ j,h j e=true

theorem valid_prepare (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : ∀ i, 0 < T i) (wp : ∀ e, 0 ≤ w e)
    {i h P} (val : valid G k w (i:=i) h P) : valid G k w h (prepare G rule k T w i P) := by
  unfold prepare
  split
  · exact val
  · have res := intervalStart_spec G rule k (T i) w cn hk (tp i) wp P val.1 val.2.1
    refine ⟨res.1,fun p hp => (res.2.1 p hp).1,?_⟩
    intro p hp act e he
    obtain ⟨_,a,ha,alive,contains⟩ := (res.2.1 p hp).2 act
    exact val.2.2 a ha alive e (contains he)

theorem valid_stage (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : ∀ i, 0 < T i) (wp : ∀ e, 0 ≤ w e)
    (i) (h : History m i) : valid G k w h (stageState G rule k T hn w i h) := by
  induction i with
  | zero =>
    obtain ⟨sep,good,_⟩ := root_valid G hn wp
    exact ⟨sep,good,fun _ _ _ _ _ j => Fin.elim0 j⟩
  | succ i ih =>
    have prev := valid_prepare G rule k T w cn hk tp wp (ih (Fin.tail h))
    have child := step_spec G k w wp prev.1 prev.2.1 (h 0)
    refine ⟨child.1,child.2.1,?_⟩
    intro q hq act e he
    obtain ⟨p,hp,hq⟩ := mem_biUnion.mp hq
    have sp := (child_spec G k w wp p (prev.2.1 p hp) (h 0)).2.1 q hq
    exact Fin.cases ((sp.2.2 act).2 e he) (prev.2.2 p hp (sp.2.2 act).1 e (sp.1 he))

theorem active_of_valid {i : ℕ} (P : History m i → Finset (Piece G)) (v : ∀ h, valid G k w h (P h))
    (dt : ℕ → ℝ) (dp : ∀ i, 0 ≤ dt i) (wp : ∀ e, 0 ≤ w e) :
    expectAt dt w (fun h => (activeCycles G k (P h):ℝ)) ≤
       ∑ C ∈ cycles G, Real.exp (-(∑ j ∈ range i,dt j)*(∑ e ∈ C,w e)) := by
  let alive (h : History m i) := univ.filter (fun e => ∀ j,h j e=true)
  have raw (h : History m i) : (activeCycles G k (P h):ℝ) ≤
      ∑ C ∈ cycles G, if ∀ e ∈ C, ∀ j,h j e=true then 1 else 0 := by
    let A := activeSet G k (P h)
    have sep : Separate G A := fun p hp q hq => (v h).1 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
    have inc (p) (hp : p ∈ A) : edges G p ⊆ alive h := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,(v h).2.2 p (mem_filter.mp hp).1 (mem_filter.mp hp).2 e he⟩
    have count := cycle_resources G sep inc
    have eq (C : Finset (Fin m)) : C ⊆ alive h ↔ ∀ e ∈ C,∀ j,h j e=true := by simp [alive,subset_iff]
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    simpa only [← eq] using (show (activeCycles G k (P h):ℝ) ≤ (((cycles G).filter (· ⊆ alive h)).card:ℝ) by exact_mod_cast count)
  apply (expectAt_mono dt w dp wp raw).trans_eq
  unfold expectAt
  simp_rw [mul_sum]; rw [sum_comm]
  apply sum_congr rfl
  intro C _
  have val := expectAt_survive dt w i C
  simp only [expectAt,mul_sum] at val
  apply Eq.trans _ val
  apply sum_congr rfl
  intro h _
  congr 1

end
end DistinctCycleLengths.Mesh.Cutoff
