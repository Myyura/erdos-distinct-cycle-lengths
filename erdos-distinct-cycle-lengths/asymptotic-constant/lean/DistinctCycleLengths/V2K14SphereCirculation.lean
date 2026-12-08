module
public import DistinctCycleLengths.V2K14SphereBracket
public import DistinctCycleLengths.V2MaskCertificate

/-! A nonzero integer linear combination of the shift coordinates suffices
to exclude a zero spherical radius. The circulation check only traverses
the binary chord space, including unions of physical cycles. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow
open Finset Mesh Mesh.Subdivision Mesh.EarCount V2XorCatalogue V2CutCatalogue V2MaskGraph

def projectionWord : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x::xs, w => (if w.testBit 0 then x else 0) + projectionWord xs (w >>> 1)

private theorem projectionWord_ofFn {n} (w : ℕ) (f : Fin n → ℤ) :
    projectionWord (List.ofFn f) w = ∑ i : Fin n, if w.testBit i.val then f i else 0 := by
  induction n generalizing w with
  | zero => simp [projectionWord]
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,projectionWord,ih]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [Nat.testBit_shiftRight,Nat.add_comm]

def visitWords (weights : List ℤ) : List ℕ → ℕ → Bool
  | [], w => w == 0 || projectionWord weights w != 0
  | g::gs, w => visitWords weights gs w && visitWords weights gs (w ^^^ g)

theorem visit_cons {ws : List ℤ} {gs : List ℕ} {g s : ℕ}
    (left : visitWords ws gs s = true) (right : visitWords ws gs (s ^^^ g) = true) :
    visitWords ws (g::gs) s = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

private theorem visit_sound {m} (fs : List (Fin m × ℕ)) (ws : List ℤ) (s : ℕ)
    (valid : visitWords ws (fs.map Prod.snd) s = true) (v : ℕ) (h : v ∈ span fs) :
    v ^^^ s = 0 ∨ projectionWord ws (v ^^^ s) ≠ 0 := by
  induction fs generalizing s v with
  | nil => simpa [span,visitWords,List.mem_singleton.mp h] using valid
  | cons p ps ih =>
    simp only [List.map_cons,visitWords,Bool.and_eq_true] at valid
    rcases List.mem_append.mp h with hv|hv
    · exact ih s valid.1 v hv
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      simpa [Nat.xor_assoc,Nat.xor_comm p.2 s] using ih (s ^^^ p.2) valid.2 u hu

def hashCoord (r : SphereRow) (k : ℤ) (e : Fin r.base.edges) :=
  ∑ j : Fin r.dim, k^j.val * r.entry e.val j.val

theorem shift_pos_of_hash (r : SphereRow) (k : ℤ) (C : Finset (Fin r.base.edges))
    (h : (∑ e ∈ C, r.hashCoord k e) ≠ 0) : 0 < r.shiftSquare C := by
  by_contra! hz
  apply h
  have coord (j : Fin r.dim) : ∑ e ∈ C, r.entry e.val j.val = 0 := by
    have one := single_le_sum (f := fun i : Fin r.dim => (∑ e ∈ C, r.entry e.val i.val)^2)
      (fun i _ => sq_nonneg _) (mem_univ j)
    have le := one.trans hz
    nlinarith only [le]
  unfold hashCoord
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [← mul_sum,coord j,mul_zero]


theorem positive_hash (r : SphereRow) (k : ℤ) (h : ∀ e, 0 < r.hashCoord k e)
    (C : Finset (Fin r.base.edges)) (hc : C ∈ Mesh.cycles r.base.graph) : 0 < r.shiftSquare C :=
  r.shift_pos_of_hash k C (sum_pos (fun e _ => h e) (((mem_cycles_iff ..).mp hc).1.1)).ne'

def basisOK (r : SphereRow) (sh : List ℕ) (fs : List (Fin r.base.edges × ℕ)) : Bool :=
  let G := r.base.graph
  let T := tree (m := r.base.edges) r.base.tree.length
  let σ := sides (m := r.base.edges) (n := r.base.vertices) sh
  decide (isolates G T σ) && fs.all (fun p =>
    decide (∀ v, boundary G (decode r.base.edges p.2) v = 0) &&
    decide (decode r.base.edges p.2 \ T = {p.1})) &&
    decide (∀ e ∉ T, e ∈ fs.map Prod.fst)

theorem checked_shift_pos (r : SphereRow) (k : ℤ) (sh : List ℕ)
    (fs : List (Fin r.base.edges × ℕ)) (top : basisOK r sh fs)
    (ws : List ℤ) (weights : List.ofFn (r.hashCoord k) = ws)
    (checked : visitWords ws (fs.map Prod.snd) 0) (C : Finset (Fin r.base.edges))
    (hc : C ∈ Mesh.cycles r.base.graph) : 0 < r.shiftSquare C := by
  simp only [basisOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at top
  have cir := circuit_iff.mpr ((mem_cycles_iff ..).mp hc)
  obtain ⟨v,hv,eq⟩ := reconstruct_words _ _ _ top.1.1 _ (fun p hp => top.1.2 p hp) C
    (circulation_iff.mp cir.2.1) (fun e _ h => top.2 e h)
  have nv : v ≠ 0 := by rintro rfl; rw [decode_zero] at eq; exact cir.1.ne_empty eq.symm
  have h := visit_sound fs ws 0 checked v hv
  simp only [Nat.xor_zero,nv,false_or] at h
  have eval : projectionWord ws v = ∑ e ∈ C, r.hashCoord k e := by
    subst ws
    rw [projectionWord_ofFn,← eq,decode,sum_filter]
  rw [eval] at h
  exact r.shift_pos_of_hash k C h

end DistinctCycleLengths.V2K14Fixed.SphereRow
