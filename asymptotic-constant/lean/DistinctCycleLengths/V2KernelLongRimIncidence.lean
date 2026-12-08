module
public import DistinctCycleLengths.V2KernelHighRankDeletion
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Endpoint reference weights for sparse kernels with long cycles.
A unit edge source has half the ambient vertex degree as its total
cycle incidence. One deletion removes exactly its own incidence. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.LongRim
open Finset Mesh Mesh.Subdivision Mesh.EarCount Deletion
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n)

def incidence (e : Fin m) (v : Fin n) : ℝ :=
  (if (G e).1=v then 1 else 0)+(if (G e).2=v then 1 else 0)

def valence (v : Fin n) : ℝ := ∑ e,incidence G e v
def visits (c : Actual G) (v : Fin n) : ℝ := (∑ e∈c.val,incidence G e v)/2
def allowance (v : Fin n) : ℝ := 1/(2*(valence G v-2))
def charge (e : Fin m) (c : Actual G) : ℝ :=
  ∑ v,incidence G e v*(allowance G v*visits G c v)

theorem sum_incidence (e : Fin m) : (∑ v,incidence G e v)=2 := by
  simp [incidence,sum_add_distrib]
  norm_num

theorem ends_sum (e : Fin m) (f : Fin n → ℝ) :
    (∑ v,incidence G e v*f v)=f (G e).1+f (G e).2 := by
  simp [incidence,add_mul,sum_add_distrib,ite_mul,eq_comm]

theorem natDegree (s : Finset (Fin m)) (v : Fin n) :
    (∑ e∈s,incidence G e v)=(degree G s v:ℝ) := by
  simp only [incidence,degree,Nat.cast_sum,Nat.cast_add]
  congr 1 with e
  split <;> split <;> norm_num

theorem visits_binary (c : Actual G) (v : Fin n) : visits G c v=0 ∨ visits G c v=1 := by
  have raw := ((mem_cycles_iff ..).mp c.property).2 v
  rw [visits,natDegree]
  rcases raw with h|h <;> simp [h]

theorem incidence_binary (noLoop : ∀ e,(G e).1≠(G e).2) (e : Fin m) (v : Fin n) :
    incidence G e v=0 ∨ incidence G e v=1 := by
  by_cases a : (G e).1=v <;> by_cases b : (G e).2=v <;>
    simp [incidence,a,b]
  exact (noLoop e (a.trans b.symm)).elim

theorem charge_bounds (low : ∀ v,3≤valence G v) (e : Fin m) (c : Actual G) :
    0≤charge G e c ∧ charge G e c≤1 := by
  have bound (v : Fin n) : 0≤allowance G v*visits G c v ∧ allowance G v*visits G c v≤1/2 := by
    have d := low v
    have pos : 0<2*(valence G v-2) := by linarith
    rcases visits_binary G c v with h|h
    · simp [h]
    · simp only [h,mul_one,allowance]
      exact ⟨by positivity,(div_le_iff₀ pos).mpr (by linarith)⟩
  unfold charge
  rw [ends_sum]
  have a := bound (G e).1
  have b := bound (G e).2
  constructor <;> linarith

theorem charge_off_cycle (low : ∀ v,3≤valence G v) (c : Actual G) :
    (∑ e∈c.valᶜ,charge G e c)=c.val.card/2 := by
  have sumV (v : Fin n) : (∑ e∈c.valᶜ,incidence G e v)=valence G v-2*visits G c v := by
    have h := sum_add_sum_compl c.val (fun e => incidence G e v)
    unfold valence visits
    linarith only [h]
  have term (v : Fin n) : (valence G v-2*visits G c v)*(allowance G v*visits G c v)=visits G c v/2 := by
    rcases visits_binary G c v with h|h
    · simp [h]
    · have ne : valence G v-2≠0 := by have := low v; linarith
      simp [h,allowance]
      field_simp
  calc
    _ = ∑ v,(valence G v-2*visits G c v)*(allowance G v*visits G c v) := by
      unfold charge
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [←sum_mul,sumV]
    _ = ∑ v,visits G c v/2 := sum_congr rfl (fun v _ => term v)
    _ = c.val.card/2 := by
      unfold visits
      rw [←sum_div,←sum_div,sum_comm]
      simp only [sum_incidence,sum_const,nsmul_eq_mul]
      ring

theorem coordinate_load (v : ∀ d,Child G d → ℝ)
    (unit : ∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1)
    (d e : Fin m) : (∑ c,if e∈c.val then extend G d (v d) c else 0)=if d=e then 0 else 1 := by
  by_cases h : d=e
  · subst e
    rw [ite_eq_left rfl]
    apply sum_eq_zero
    intro c _
    by_cases h : d∈c.val <;> simp [h,extend]
  · have trans := total G d (v d) (fun c x => if e∈c.val then x else 0) (by simp)
    rw [ite_eq_right h,trans,←unit d ⟨e,Ne.symm h⟩]
    apply sum_congr rfl
    intro t _
    have eq : e∈((map G d t).val).val ↔ (⟨e,Ne.symm h⟩ : Survives d)∈t.val :=
      mem_map' (f:=Function.Embedding.subtype (fun e : Fin m => e≠d)) (a:=(⟨e,Ne.symm h⟩ : Survives d))
    simp [eq]

theorem child_visits (v : ∀ d,Child G d → ℝ)
    (unit : ∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1)
    (d : Fin m) (z : Fin n) :
    (∑ c,extend G d (v d) c*visits G c z)=(valence G z-incidence G d z)/2 := by
  calc
    _ = (∑ e,(∑ c : Actual G,if e∈c.val then extend G d (v d) c else 0)*incidence G e z)/2 := by
      unfold visits
      simp only [←mul_div_assoc,←sum_div]
      congr 1
      simp only [mul_sum,sum_mul,ite_mul,zero_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [←sum_filter]
      simp
    _ = _ := by
      simp only [coordinate_load G v unit,ite_mul,zero_mul,one_mul,eq_comm (a:=d)]
      have part := sum_erase_add (s:=univ) (fun e => incidence G e z) (mem_univ d)
      simp only [valence]
      congr 1
      rw [←sum_erase_add (s:=univ) (fun e => if e=d then 0 else incidence G e z) (mem_univ d)]
      simp only [ite_true,add_zero]
      calc
        _ = ∑ e∈univ.erase d,incidence G e z := sum_congr rfl (fun e he => ite_eq_right (ne_of_mem_erase he))
        _ = _ := eq_sub_of_add_eq part

end
end DistinctCycleLengths.V2.TwoState.Hull.LongRim
