module
public import DistinctCycleLengths.V2KernelExplicitReserve

/-! A finite physical weight table can certify any rational target score.
The same payment realizes its bounds, all edge and character loads, and
the entropy inequality. This allows the strong target on ordinary
rank-nine rows and the smaller reserve of an exceptional constituent. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
open Finset Mesh Mesh.EarCount Mesh.Subdivision V2XorCatalogue V2CutCatalogue V2MaskGraph V2C8Raw Kernels Kernels.DiagonalScalar
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem physical_score_target (g d : ℕ) (rs : List (ℕ × ℕ)) (walks : List ℕ)
    (a : Chart) (target : ℚ) (support : supportCheck g d rs walks)
    (topology : topologyCheck (packedEndpoints g) a)
    (mass : rs.all (fun p => ReserveArithmetic.massOK d p.2))
    (walsh : Walsh.good (a.indices (size g)) d rs)
    (score : target * 1000000 ≤ ((rs.map (fun p => ReserveArithmetic.lowerHeight d p.2)).sum : ℚ)) :
    HasReserve (kernelFromPacked g).graph
      ((target:ℝ) - scoreBaseline ((size g:ℝ) - order g + 1)) := by
  simp only [supportCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at support
  obtain ⟨⟨⟨⟨hd,same⟩,geo⟩,nd⟩,unit⟩ := support
  let G : Edges (size g) (order g) := packedEndpoints g
  let C (i : Fin rs.length) := decode (size g) rs[i].1
  let w (i : Fin rs.length) : ℚ := rs[i].2/(d:ℚ)
  have localOK (i : Fin rs.length) : simpleWide g (walks[i.val]'(same ▸ i.isLt)) rs[i].1 := by
    have inside : i.val < (rs.zip walks).length := by rw [List.length_zip,←same,min_self]; exact i.isLt
    have h := geo ((rs.zip walks)[i.val]'inside) (List.getElem_mem inside)
    rw [List.getElem_zip] at h
    exact h
  have valid (i : Fin rs.length) : Circuit G (C i) := by
    change Circuit (kernelFromPacked g).graph (decode (size g) rs[i].1)
    exact (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp (geometryWide (localOK i)))
  have small (i : Fin rs.length) : rs[i].1 < 2^(size g) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (localOK i)).2
  rw [←List.ofFn_getElem_eq_map rs Prod.fst,List.nodup_ofFn] at nd
  have unique : Function.Injective C := fun i j eq => nd (decode_injective_of_lt (small i) (small j) eq)
  let P : Payment G := ⟨Fin rs.length,inferInstance,C,valid,unique,fun i _ => ⟨w i,0⟩⟩
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have hm (i : Fin rs.length) := List.all_eq_true.mp mass rs[i] (List.getElem_mem i.isLt)
  have hnum (i : Fin rs.length) :
      0 < rs[i].2 ∧ 2*rs[i].2 ≤ d ∧ 2^(shift d rs[i].2)*rs[i].2 ≤ d := by
    have h := hm i
    simp only [ReserveArithmetic.massOK,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have positive (i : Fin rs.length) : 0<w i := div_pos (by exact_mod_cast (hnum i).1) hdq
  refine ⟨P,⟨?_,?_,?_⟩,?_⟩
  · intro _ e
    have all := congrArg (fun n : ℕ => (n:ℚ)/d) (unit e.val e.isLt)
    rw [list_sum] at all
    simp only [Nat.cast_sum,apply_ite,Nat.cast_zero,div_self hdq.ne'] at all
    rw [Finset.sum_div] at all
    have physical : (∑ i, if e∈C i then w i else 0)=1 := by
      refine Eq.trans ?_ all
      apply sum_congr rfl
      intro i _
      simp only [C,w,decode,mem_filter,mem_univ,true_and,ite_div,zero_div]
    have real := congrArg (Rat.castHom ℝ) physical
    simpa [P,Payment.load,apply_ite Rat.cast] using real
  · intro i _
    have bound : w i≤1/2 := by
      apply (div_le_iff₀ hdq).mpr
      have h : 2*(rs[i].2:ℚ) ≤ d := by exact_mod_cast (hnum i).2.1
      linarith
    change 0≤(w i:ℝ) ∧ (w i:ℝ)≤1/2
    constructor
    · exact_mod_cast (positive i).le
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr bound
  · intro _ χ add nz
    have top := topology_of_check _ a topology
    simp only [Chart.topology,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at top
    obtain ⟨⟨⟨distinct,cut⟩,base⟩,cover⟩ := top
    have tested := all_character_load_of_cotree G (a.indices _).toFinsetᶜ (a.shore _ _) cut
      (a.basis _) base (by simpa using cover) C (fun i => (valid i).2.1) (fun i => (w i:ℝ))
      (by
        intro A sub ne
        have check := Walsh.good_cotree_load (a.indices _) distinct d rs walsh A (by simpa using sub) ne
        rw [list_sum] at check
        have q := (Nat.cast_le (α:=ℚ)).mpr check
        simp only [Nat.cast_sum,apply_ite,Nat.cast_zero] at q
        have lower : (1:ℚ) ≤ ∑ i, if chordParity A (C i) ≠ 0 then w i else 0 := by
          apply (le_div_iff₀ hdq).mpr (by simpa using q) |>.trans_eq
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro i _
          simp only [C,w,ite_div,zero_div,ite_not]
          split <;> split <;> first | rfl | contradiction
        simpa only [Rat.cast_one,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero] using
          (Rat.cast_le (K:=ℝ)).mpr lower) χ add nz
    exact tested.trans_eq (sum_congr rfl (fun i _ => by by_cases h : χ (C i)=0 <;> simp [P,h]))
  · intro _
    have each (i : Fin rs.length) :
        (ReserveArithmetic.lowerHeight d rs[i].2:ℚ) ≤ 1000000*finiteEntropyLower (w i) (shift d rs[i].2) := by
      have q := (Int.cast_le (R:=ℚ)).mpr (lowerHeight_le d rs[i].2 hd (hm i))
      have h : (ReserveArithmetic.lowerHeight d rs[i].2:ℚ) ≤ (floorScore d (0,rs[i].2):ℚ) := by simpa using q
      exact h.trans (Int.floor_le _)
    have approx := sum_le_sum (s:=univ) (fun i _ => each i)
    rw [←mul_sum] at approx
    rw [list_sum] at score
    push_cast at score
    have lo : target ≤ ∑ i,finiteEntropyLower (w i) (shift d rs[i].2) := by linarith only [score,approx]
    have result := (Rat.cast_le (K:=ℝ)).mpr lo
    push_cast at result
    have actual (i : Fin rs.length) := finiteEntropyLower_le _ _ (positive i) (by
      unfold w
      rw [←mul_div_assoc]
      exact (div_le_one hdq).mpr (by exact_mod_cast (hnum i).2.2))
    have total := result.trans (sum_le_sum (s:=univ) (fun i _ => actual i))
    change _ ≤ (∑ i,entropyValue (w i))-scoreBaseline ((Fintype.card (Fin (size g)):ℝ)-Fintype.card (Fin (order g))+1)
    rw [Fintype.card_fin,Fintype.card_fin]
    exact sub_le_sub_right total _

end
end DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
