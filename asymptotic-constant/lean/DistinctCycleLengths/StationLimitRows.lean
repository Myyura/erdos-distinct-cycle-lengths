module
public import DistinctCycleLengths.StationLimitCutoffs
public import DistinctCycleLengths.StationEuler
public import DistinctCycleLengths.StationInventory
public import DistinctCycleLengths.ExhaustionInterfaces

/-! The two rectangle coordinates as finite sums over the actual source
rows, including the fixed-station-count rank-tail bound. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Filter Mesh MeasureTheory MetricFamily Mesh.Subdivision
open scoped Topology Classical

structure AtomRow where
  v : ℕ
  paths : Fin v → ℕ
  rank : ℕ
  cycles : ℕ

def Row.atom {m n : ℕ} {G : Edges m n} (row : Row G) : AtomRow := match row with
  | .background _ => ⟨0,Fin.elim0,0,0⟩
  | .stations s => ⟨s.stationCount,fun i => (RigidApex.terminalPaths s.station i).card,
    if 0<s.stationCount then m+1-n else 0,(cycles G).card⟩

def AtomRow.high (a : AtomRow) (V h : ℕ) : ℕ :=
  if V<a.v ∧ 2≤a.v then (univ.filter (fun i => h<a.paths i)).card else 0

def AtomRow.strip (a : AtomRow) (V h : ℕ) : ℕ :=
  if a.v ≤ V ∧ h<a.cycles then a.rank else 0

def AtomRow.clipped (a : AtomRow) (V h : ℕ) : ℕ :=
  if V<a.v ∧ 2≤a.v then ∑ i,min (a.paths i) h else 0

theorem AtomRow.clip_eq (a : AtomRow) (V h : ℕ) :
    (∑ j ∈ range h,a.high V j) = a.clipped V h := by
  by_cases many : V<a.v ∧ 2≤a.v
  · simp only [high,clipped,many,and_self,ite_true,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_filter]
    have eq : (range h).filter (· < a.paths i) = range (min (a.paths i) h) := by ext j; simp [and_comm]
    rw [eq,card_range]
  · simp [high,clipped,many]

theorem AtomRow.high_v (a : AtomRow) (h : ℕ) : Antitone (fun V => a.high V h) := by
  intro V W le
  simp only [high]; split_ifs <;> omega

theorem AtomRow.high_p (a : AtomRow) (V : ℕ) : Antitone (a.high V) := by
  intro h k le
  unfold high
  split
  · exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,le.trans_lt (mem_filter.mp hi).2⟩)
  · rfl

theorem AtomRow.strip_v (a : AtomRow) (h : ℕ) : Monotone (fun V => a.strip V h) := by
  intro V W le
  simp only [strip]; split_ifs <;> omega

theorem AtomRow.strip_q (a : AtomRow) (V : ℕ) : Antitone (a.strip V) := by
  intro h k le
  simp only [strip]; split_ifs <;> omega

theorem AtomRow.strip_difference (a : AtomRow) {V W : ℕ} (le : V≤W) (h : ℕ) :
    a.strip W h + a.strip V 0 ≤ a.strip V h + a.strip W 0 := by
  simp only [strip]; split_ifs <;> omega

theorem Row.atom_bound {m n : ℕ} {G : Edges m n} (row : Row G) (V h : ℕ) :
    row.atom.high V h ≤ 2*(m+1-n) ∧ row.atom.strip V h ≤ m+1-n := by
  cases row with
  | background _ => simp [Row.atom,AtomRow.high,AtomRow.strip]
  | stations s =>
    simp only [Row.atom,AtomRow.high,AtomRow.strip]
    constructor
    · by_cases many : V < s.stationCount ∧ 2 ≤ s.stationCount
      · simp only [many,and_self,ite_true]
        have eq := s.rank_eq (by omega : 1≤s.stationCount)
        apply (card_le_univ _).trans
        rw [Fintype.card_fin]
        omega
      · simp [many]
    · by_cases test : s.stationCount ≤ V ∧ h < (cycles G).card
      · simp only [test,and_self,ite_true]
        by_cases pos : 0<s.stationCount <;> simp [pos]
      · simp [test]

theorem Row.strip_cost {m n : ℕ} {G : Edges m n} (row : Row G) (conn : MetricTrees.spans G univ)
    {V h H : ℕ} (large : 2^(2*(V*(H+1))) ≤ h) :
    row.atom.strip V h ≤ 2*row.rankTail H := by
  cases row with
  | background _ => simp [Row.atom,AtomRow.strip,Row.rankTail]
  | stations s =>
    simp only [Row.atom,AtomRow.strip,Row.rankTail]
    by_cases test : s.stationCount ≤ V ∧ h < (cycles G).card
    · simp only [test,and_self,ite_true]
      by_cases pos : 0<s.stationCount
      · simp only [pos,ite_true]
        have high : 2*(V*(H+1)) < m+1-n := by
          by_contra! small
          have p := Nat.pow_le_pow_right (show 0<2 by decide) small
          have q := Structure.cycles_plus_one_le_pow G conn
          omega
        have boundary := s.rank_eq pos
        have each (i : Fin s.stationCount) : s.stationRank i ≤ (if H<s.stationRank i then s.stationRank i else 0)+H := by split_ifs <;> omega
        have rank := sum_le_sum (s:=univ) (fun i _ => each i)
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at rank
        have part := Nat.mul_le_mul_right (H+1) test.1
        have charge : m+1-n ≤ (∑ i,if H<s.stationRank i then s.stationRank i else 0)+V*(H+1) := by
          apply boundary.le.trans
          calc
            _ ≤ ((∑ i,if H<s.stationRank i then s.stationRank i else 0) + s.stationCount*H) + s.stationCount :=
              Nat.add_le_add rank (Nat.sub_le ..)
            _ = (∑ i,if H<s.stationRank i then s.stationRank i else 0)+s.stationCount*(H+1) := by ring
            _ ≤ _ := Nat.add_le_add_left part _
        omega
      · simp [pos]
    · simp [test]

namespace Decoration
variable {I : Type*} [Fintype I] {F : MetricFamily I} (d : Decoration F)

def thresholds : ThresholdProfile where
  high V h := ∑ i,((d.row i).atom.high V h:ℝ)*(F.law i).real Set.univ
  rank V h := ∑ i,((d.row i).atom.strip V h:ℝ)*(F.law i).real Set.univ

theorem clip_thresholds (V h : ℕ) :
    ∑ j ∈ range h,d.thresholds.high V j = ∑ i,((d.row i).atom.clipped V h:ℝ)*(F.law i).real Set.univ := by
  change (∑ j ∈ range h, ∑ i,_) = _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,← Nat.cast_sum,AtomRow.clip_eq]

theorem thresholds_bound {R : ℝ} (bud : F.integratedRank ≤ R) : d.thresholds.Bounded (2*R) := by
  have nonneg : 0 ≤ F.integratedRank :=
    sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  have mb {f g : I → ℕ} (le : ∀ i,f i≤g i) :
      ∑ i,(f i:ℝ)*(F.law i).real Set.univ ≤ ∑ i,(g i:ℝ)*(F.law i).real Set.univ :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le i)) measureReal_nonneg)
  constructor
  · intro V h
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg),?_⟩
    have s := mb (fun i => ((d.row i).atom_bound V h).1)
    change (∑ i,((d.row i).atom.high V h:ℝ)*(F.law i).real Set.univ) ≤ 2*R
    exact s.trans
      (show (∑ i,((2*(F.edges i+1-F.vertices i):ℕ):ℝ)*(F.law i).real Set.univ) ≤ 2*R by
        simp only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← mul_sum]; exact mul_le_mul_of_nonneg_left bud (by norm_num))
  · intro V h
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg),?_⟩
    exact (mb (fun i => ((d.row i).atom_bound V h).2)).trans (show F.integratedRank≤2*R by linarith)
  · intro h V W hv
    exact mb (fun i => (d.row i).atom.high_v h hv)
  · intro V h k hk
    exact mb (fun i => (d.row i).atom.high_p V hk)
  · intro h V W hv
    exact mb (fun i => (d.row i).atom.strip_v h hv)
  · intro V h k hk
    exact mb (fun i => (d.row i).atom.strip_q V hk)
  · intro V W h hv
    have s := mb (fun i => (d.row i).atom.strip_difference hv h)
    simp only [Nat.cast_add,add_mul,sum_add_distrib] at s
    unfold thresholds
    dsimp only
    linarith only [s]

theorem finite_rank_bound (adm : F.Admissible) {V h H : ℕ} (large : 2^(2*(V*(H+1))) ≤ h) :
    d.thresholds.rank V h ≤ 2*d.stationTail H := by
  have bound (i : I) := (d.row i).strip_cost (by simpa [MetricTrees.spans] using (cut_iff_vertex _ _).mp (adm i).2.1) large
  apply le_of_le_of_eq (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (bound i)) (measureReal_nonneg (μ:=F.law i) (s:=Set.univ))))
  simp [Decoration.stationTail,Nat.cast_mul,mul_assoc,mul_sum]

end Decoration
end DistinctCycleLengths.Stations
