import Q4.Candidate.ConstructionBitGeometryResources
import Q4.Candidate.EncodedReduction

/-! Binary-indexed reads of an explicit source permutation table. No
permutation function is called by the executed geometry program. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.OriginalVertexLayout

def readWordAt : List Word → Word → Run Word
  | [],_ => ⟨[],1⟩
  | w::ws,ix =>
    let z := BinaryWordArithmetic.compare ix []
    if z.result.2 then ⟨w,z.steps+3⟩
    else let d := subtract ix [true]; let r := readWordAt ws d.result
      ⟨r.result,z.steps+d.steps+r.steps+4⟩

theorem readWordAt_result (ws : List Word) (ix : Word) :
    (readWordAt ws ix).result=(ws[value ix]?).getD [] := by
  induction ws generalizing ix with
  | nil => simp [readWordAt]
  | cons w ws ih =>
    have hz := (compare_correct ix []).2
    simp only [value] at hz
    simp only [readWordAt]
    split_ifs with h
    · simp [hz.mp h]
    · have hp : 0<value ix := by
        have hn : value ix≠0 := fun e => h (hz.mpr e)
        omega
      have hs := subtract_value ix [true] (by simp only [value,bit,ite_true]; omega)
      have hv : value (subtract ix [true]).result+1=value ix := by simpa [value,bit] using hs
      rw [ih,←hv]
      rfl

theorem readWordAt_length (ws : List Word) (ix : Word) (L : ℕ)
    (h : ∀w∈ws,w.length≤L) : (readWordAt ws ix).result.length≤L := by
  induction ws generalizing ix with
  | nil => simp [readWordAt]
  | cons w ws ih =>
    simp only [readWordAt]
    split_ifs
    · exact h w (by simp)
    · exact ih _ (fun x hx => h x (by simp [hx]))

theorem readWordAt_steps (ws : List Word) (ix : Word) (L : ℕ) (hL : 1≤L) (hi : ix.length≤L) :
    (readWordAt ws ix).steps≤ws.length*(30*L+30)+1 := by
  induction ws generalizing ix with
  | nil => simp [readWordAt]
  | cons w ws ih =>
    have hz := compare_steps ix []
    have hd := subtract_steps ix [true]
    have hl : (subtract ix [true]).result.length≤L := by simp only [subtract_length,List.length_cons,List.length_nil]; omega
    have hr := ih (subtract ix [true]).result hl
    simp only [List.length_nil,List.length_cons] at hz hd
    simp only [readWordAt,List.length_cons]
    split_ifs <;> simp only <;> nlinarith

def sourceWords (x : PermutationInput) : Run (List Word) :=
  mapRun (fun v : Fin x.n => unaryWord v.val) x.order

theorem sourceWords_result (x : PermutationInput) :
    (sourceWords x).result=x.order.map (fun v => (unaryWord v.val).result) := mapRun_result _ _

theorem sourceWords_length (x : PermutationInput) : (sourceWords x).result.length=x.n := by
  simp [sourceWords_result,x.length]

theorem sourceWords_width (x : PermutationInput) : ∀w∈(sourceWords x).result,w.length≤x.n+1 := by
  intro w hw
  rw [sourceWords_result] at hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  exact (unaryWord_length v.val).trans (by omega)

theorem sourceWords_steps (x : PermutationInput) :
    (sourceWords x).steps≤x.n*(30*(x.n+1)^2+2)+1 := by
  have h := mapRun_steps (fun v : Fin x.n => unaryWord v.val) x.order (30*(x.n+1)^2)
    (fun v _ => (unaryWord_steps v.val).trans (by gcongr; omega))
  simpa only [sourceWords,x.length] using h

theorem permutation_get (x : PermutationInput) (v : Fin x.n) :
    x.permutation v=x.order.get ⟨v.val,by rw [x.length]; exact v.isLt⟩ := rfl

theorem sourceWords_read (x : PermutationInput) (v : Fin x.n) (ix : Word) (hi : value ix=v.val) :
    value (readWordAt (sourceWords x).result ix).result=(x.permutation v).val := by
  rw [readWordAt_result,hi,sourceWords_result]
  have hv : v.val<x.order.length := by rw [x.length]; exact v.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hv,Option.map_some,Option.getD_some,unaryWord_value]
  rfl

def partner (ws : List Word) (n q j : ℕ) : Run Word :=
  let nw := unaryWord n
  let qw := unaryWord q
  let jw := unaryWord j
  let qr := divide jw.result qw.result
  let pv := readWordAt ws qr.result.quotient
  let n1 := subtract nw.result [true]
  let q1 := subtract qw.result [true]
  let rv := subtract n1.result pv.result
  let rk := subtract q1.result qr.result.remainder
  let mul := canonicalMultiply rv.result qw.result
  let out := add mul.result rk.result
  ⟨out.result,nw.steps+qw.steps+jw.steps+qr.steps+pv.steps+n1.steps+q1.steps+rv.steps+rk.steps+mul.steps+out.steps+12⟩

theorem latePhysical_value {n q : ℕ} (pi : Equiv.Perm (Fin n)) (j : Fin (n*q)) :
    (latePhysical pi j).val=(n-1-(pi j.divNat).val)*q+(q-1-j.val%q) := by
  simp only [latePhysical,Equiv.trans_apply,Equiv.prodCongr_apply,finProdFinEquiv,Equiv.coe_fn_mk,
    Equiv.symm_mk,Fin.revPerm]
  dsimp
  have hv : n-((pi j.divNat).val+1)=n-1-(pi j.divNat).val := by omega
  have hk : q-(j.val%q+1)=q-1-j.val%q := by omega
  rw [hv,hk]
  ring

theorem partner_value (x : PermutationInput) (q : ℕ) (hq : 0<q) (j : Fin (x.n*q)) :
    value (partner (sourceWords x).result x.n q j.val).result=(latePhysical x.permutation j).val := by
  let nw := unaryWord x.n
  let qw := unaryWord q
  let jw := unaryWord j.val
  let qr := divide jw.result qw.result
  let pv := readWordAt (sourceWords x).result qr.result.quotient
  have hn : 0<x.n := by have hj := j.isLt; nlinarith
  have hqr := divide_quotient_remainder jw.result qw.result (by simpa [qw,unaryWord_value] using hq)
  have hqr' : value qr.result.quotient=j.val/q ∧ value qr.result.remainder=j.val%q := by
    simpa [qr,jw,qw,unaryWord_value] using hqr
  have hpv : value pv.result=(x.permutation j.divNat).val := sourceWords_read x j.divNat _ hqr'.1
  have hn1 := subtract_value nw.result [true] (by simp only [nw,unaryWord_value,value,bit,ite_true]; omega)
  have hq1 := subtract_value qw.result [true] (by simp only [qw,unaryWord_value,value,bit,ite_true]; omega)
  have hn1' : value (subtract nw.result [true]).result=x.n-1 := by
    have hh : value (subtract nw.result [true]).result+1=x.n := by
      simpa only [show value [true]=1 from rfl,show value nw.result=x.n from unaryWord_value _] using hn1
    omega
  have hq1' : value (subtract qw.result [true]).result=q-1 := by
    have hh : value (subtract qw.result [true]).result+1=q := by
      simpa only [show value [true]=1 from rfl,show value qw.result=q from unaryWord_value _] using hq1
    omega
  have hrv := subtract_value (subtract nw.result [true]).result pv.result (by
    rw [hn1',hpv]
    have hh := (x.permutation j.divNat).isLt
    omega)
  have hrk := subtract_value (subtract qw.result [true]).result qr.result.remainder (by
    rw [hq1',hqr'.2]
    have hh := Nat.mod_lt j.val hq
    omega)
  have hrv' : value (subtract (subtract nw.result [true]).result pv.result).result=x.n-1-(x.permutation j.divNat).val := by
    rw [hn1',hpv] at hrv
    omega
  have hrk' : value (subtract (subtract qw.result [true]).result qr.result.remainder).result=q-1-j.val%q := by
    rw [hq1',hqr'.2] at hrk
    omega
  change value (add (canonicalMultiply (subtract (subtract nw.result [true]).result pv.result).result qw.result).result
    (subtract (subtract qw.result [true]).result qr.result.remainder).result).result=_
  rw [add_value,canonicalMultiply_value,hrv',hrk',show value qw.result=q from unaryWord_value q,latePhysical_value]

#print axioms readWordAt_result
#print axioms readWordAt_length
#print axioms readWordAt_steps
#print axioms sourceWords_result
#print axioms sourceWords_length
#print axioms sourceWords_width
#print axioms sourceWords_steps
#print axioms permutation_get
#print axioms sourceWords_read
#print axioms latePhysical_value
#print axioms partner_value
end Q4.Candidate.ConstructionBitGeometry
