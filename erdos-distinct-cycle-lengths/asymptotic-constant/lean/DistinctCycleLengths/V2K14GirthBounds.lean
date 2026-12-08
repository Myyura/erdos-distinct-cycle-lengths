module
public import DistinctCycleLengths.V2K14FixedSpectrum
public import DistinctCycleLengths.EvenCircuits
public import DistinctCycleLengths.MeshSubdivisionRows

/-! A distance certificate for a lower bound on every weighted cycle.
For the largest edge in a cycle, each integer level crossed by that edge
must also be crossed by another cycle edge. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Girth
open Mesh Mesh.EarCount Mesh.Subdivision Finset V2K14Fixed

private def levels (a b : ℕ) := Finset.Ico (min a b) (max a b)
def width (a b : ℕ) := max a b - min a b

private theorem moment_bit (a b t : ℕ) :
    (if a ≤ t then (1 : ZMod 2) else 0) + (if b ≤ t then 1 else 0) =
      (if t ∈ levels a b then 1 else 0) := by
  simp only [levels,Finset.mem_Ico]
  split_ifs <;> first | rfl | decide | omega

private theorem level_cover {m n} (G : Mesh.Edges m n) {S : Finset (Fin m)}
    (even : Circulation G S) (e : Fin m) (mem : e ∈ S) (p : Fin n → ℕ) :
    levels (p (G e).1) (p (G e).2) ⊆
      (S.erase e).biUnion (fun f => levels (p (G f).1) (p (G f).2)) := by
  intro t ht
  by_contra miss
  have off (f) (hf : f ∈ S.erase e) : t ∉ levels (p (G f).1) (p (G f).2) :=
    fun h => miss (mem_biUnion.mpr ⟨f,hf,h⟩)
  have parity := even (fun v => if p v ≤ t then 1 else 0)
  unfold moment at parity
  simp_rw [moment_bit] at parity
  rw [←sum_erase_add _ _ mem, sum_eq_zero (fun f hf => ite_eq_right (off f hf)), ite_eq_left ht] at parity
  norm_num at parity

theorem cycle_lower {m n} (G : Mesh.Edges m n) (w : Fin m → ℕ) (k : ℕ)
    (p : Fin m → Fin n → ℕ)
    (endpoints : ∀ e, k ≤ w e + width (p e (G e).1) (p e (G e).2))
    (lipschitz : ∀ e f, f < e → width (p e (G f).1) (p e (G f).2) ≤ w f)
    {S : Finset (Fin m)} (cycle : S ∈ Mesh.cycles G) : k ≤ ∑ f ∈ S, w f := by
  obtain ⟨nonempty,even,_⟩ := circuit_iff.mpr ((mem_cycles_iff G S).mp cycle)
  let e := S.max' nonempty
  have he : e ∈ S := S.max'_mem nonempty
  have cover := card_le_card (level_cover G even e he (p e))
  have bound := cover.trans card_biUnion_le
  simp only [levels,Nat.card_Ico] at bound
  have costs := sum_le_sum (s:=S.erase e) (fun f hf => lipschitz e f
    (lt_of_le_of_ne (S.le_max' _ (mem_of_mem_erase hf)) (ne_of_mem_erase hf)))
  rw [←sum_erase_add S w he]
  unfold width at endpoints costs
  exact (endpoints e).trans (by omega)

def low (r : AffineRow) (e : Fin r.edges) : ℕ := min r.weights[e.val].1 r.weights[e.val].2

def lookup (table : List (List ℕ)) (e v : ℕ) : ℕ := ((table[e]?.getD [])[v]?).getD 0

def required (r : AffineRow) : ℕ := (645*r.edgeDen+319)/320

def checks (r : AffineRow) (table : List (List ℕ)) : Bool :=
  decide ((0 < r.edgeDen ∧ 403*50000*r.edgeDen ≤ 300*33323*required r) ∧ ∀ e : Fin r.edges,
    required r ≤ low r e + width (lookup table e (r.graph e).1) (lookup table e (r.graph e).2) ∧
    ∀ f : Fin r.edges, f < e →
      width (lookup table e (r.graph f).1) (lookup table e (r.graph f).2) ≤ low r f)

theorem checks_lower {r : AffineRow} {table : List (List ℕ)} (ok : checks r table)
    {S : Finset (Fin r.edges)} (cycle : S ∈ Mesh.cycles r.graph) : required r ≤ ∑ f ∈ S, low r f := by
  obtain ⟨_,h⟩ := of_decide_eq_true ok
  exact cycle_lower _ _ _ (fun e v => lookup table e v) (fun e => (h e).1)
    (fun e => (h e).2) cycle

def checkList : List AffineRow → List (List (List ℕ)) → Bool
  | [], [] => true
  | r::rs, t::ts => checks r t && checkList rs ts
  | _, _ => false

theorem checkList_sound {rs : List AffineRow} {ts} (ok : checkList rs ts) :
    ∀ r ∈ rs, ∃ t, checks r t := by
  induction rs generalizing ts with
  | nil => simp
  | cons a as ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [checkList,Bool.and_eq_true] at ok
      obtain ⟨head,tail⟩ := ok
      intro r hr
      rcases List.mem_cons.mp hr with rfl|h
      · exact ⟨_,head⟩
      · exact ih tail _ h

open MetricFamily MeasureTheory Set
open scoped ENNReal

private theorem endpoint_lower (r : AffineRow) (table) (ok : checks r table)
    (S : Finset (Fin r.edges)) (cycle : S ∈ Mesh.cycles r.graph)
    (f : Fin r.edges → ℕ) (h : ∀ e, low r e ≤ f e) :
    4/3+1/100 ≤ ∑ e ∈ S, AffineRow.scale*(f e:ℝ)/r.edgeDen := by
  obtain ⟨hc,_⟩ := of_decide_eq_true ok
  have bound := (checks_lower ok cycle).trans (sum_le_sum (fun e _ => h e))
  have den : 0 < (r.edgeDen:ℝ) := by exact_mod_cast hc.1
  have hc' : (403:ℝ)*50000*(r.edgeDen:ℝ) ≤ 300*33323*(required r:ℝ) := by exact_mod_cast hc.2
  have len : (required r:ℝ) ≤ ∑ e ∈ S, (f e:ℝ) := by exact_mod_cast bound
  rw [←sum_div,←mul_sum]
  apply (le_div_iff₀ den).mpr
  unfold AffineRow.scale
  linarith

/-- Every labelled cycle in this row spends zero reservoir capacity; its
two endpoint lengths lie on or beyond the reservoir's right endpoint. -/
theorem row_zero {r : AffineRow} {table} (ok : checks r table) :
    (∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C)) (Ioo (4/3) (4/3+1/100)) = 0 := by
  rw [Measure.finsetSum_apply]
  apply sum_eq_zero
  intro C hC
  have left : 4/3+1/100 ≤ lengthOn C r.start :=
    endpoint_lower r _ ok _ hC _ (fun _ => min_le_left ..)
  have right : 4/3+1/100 ≤ lengthOn C r.finish :=
    endpoint_lower r _ ok _ hC _ (fun _ => min_le_right ..)
  rw [r.cycle_law,AffineRow.band]
  split_ifs
  · have outside : lengthOn C r.start ∉ Set.Ioo (4/3) (4/3+1/100) := fun f => left.not_gt f.2
    simp only [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioo,
      Set.indicator_of_notMem outside,smul_zero]
  · have empty : Ioo (4/3:ℝ) (4/3+1/100) ∩
        Ioo (min (lengthOn C r.start) (lengthOn C r.finish)) (max (lengthOn C r.start) (lengthOn C r.finish)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x h => (not_lt_of_ge (le_min left right)) (h.2.1.trans h.1.2)
    rw [V2Affine.intervalLaw]
    simp only [Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo,empty,measure_empty,smul_zero]

theorem family_zero (rs : List AffineRow) (all : ∀ r ∈ rs, ∃ table, checks r table) :
    (V2K14Fixed.family rs).cycleMeasure (Ioo (4/3) (4/3+1/100)) = 0 := by
  unfold cycleMeasure
  rw [Measure.finsetSum_apply]
  apply sum_eq_zero
  intro i _
  obtain ⟨t, ok⟩ := all rs[i] (List.getElem_mem ..)
  exact row_zero (r:=rs[i]) (table:=t) ok

end DistinctCycleLengths.V2K14.Girth
