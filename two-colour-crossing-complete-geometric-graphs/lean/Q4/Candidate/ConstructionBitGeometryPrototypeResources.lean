import Q4.Candidate.ConstructionBitGeometryPrototypes

/-! Resource bounds for the permutation-dependent prototype evaluator and
its four concrete list tables. -/
set_option maxRecDepth 4096

namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.InsertionBit Q4.Candidate.GeometryExpression
open Q4.Candidate.GeometryBitExpressions Q4.Candidate.EncodedReduction

private theorem coord_offset (a b : ℕ) (h : a≤b) : 3+a+1≤b+7 := by omega
private theorem row_increase (S a b : ℕ) (h : a≤b) : S*(a+1+2)+1≤S*(b+3)+1 := by nlinarith

def partnerCost (N L : ℕ) : ℕ := 2000*(N+1)*(L+1)^2

theorem partner_resources (ws : List Word) (n q j L : ℕ) (hL : 1≤L)
    (hn : n+1≤L) (hq : q+1≤L) (hj : j+1≤L) (hws : ∀w∈ws,w.length≤L) :
    (partner ws n q j).result.length≤2*L+1 ∧ (partner ws n q j).steps≤partnerCost ws.length L := by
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
  have hnw : nw.result.length≤L := (unaryWord_length n).trans hn
  have hqw : qw.result.length≤L := (unaryWord_length q).trans hq
  have hjw : jw.result.length≤L := (unaryWord_length j).trans hj
  have hqr := divide_lengths jw.result qw.result
  change qr.result.quotient.length=jw.result.length ∧ qr.result.remainder.length≤jw.result.length+qw.result.length at hqr
  have hpv : pv.result.length≤L := readWordAt_length ws qr.result.quotient L hws
  have hn1 : n1.result.length≤L := by simp only [n1,subtract_length,List.length_cons,List.length_nil]; omega
  have hq1 : q1.result.length≤L := by simp only [q1,subtract_length,List.length_cons,List.length_nil]; omega
  have hrv : rv.result.length≤L := by simp only [rv,subtract_length]; omega
  have hrk : rk.result.length≤2*L := by simp only [rk,subtract_length]; omega
  have hmul : mul.result.length≤2*L := (canonicalMultiply_length rv.result qw.result).trans (by omega)
  have hout : out.result.length≤2*L+1 := (add_length mul.result rk.result).trans (by omega)
  refine ⟨hout,?_⟩
  have cn : nw.steps≤30*(L+1)^2 := (unaryWord_steps n).trans (by gcongr; omega)
  have cq : qw.steps≤30*(L+1)^2 := (unaryWord_steps q).trans (by gcongr; omega)
  have cj : jw.steps≤30*(L+1)^2 := (unaryWord_steps j).trans (by gcongr; omega)
  have cqr : qr.steps≤200*(L+1)^2 := (divide_steps jw.result qw.result).trans (by
    calc
      100*(jw.result.length+1)*(jw.result.length+qw.result.length+1)≤100*(L+1)*(2*(L+1)) := by gcongr; omega
      _ = 200*(L+1)^2 := by ring)
  have cpv : pv.steps≤ws.length*(30*L+30)+1 := readWordAt_steps ws qr.result.quotient L hL (by omega)
  have cn1 : n1.steps≤20*L+3 := (subtract_steps nw.result [true]).trans (by simp only [List.length_cons,List.length_nil]; omega)
  have cq1 : q1.steps≤20*L+3 := (subtract_steps qw.result [true]).trans (by simp only [List.length_cons,List.length_nil]; omega)
  have crv : rv.steps≤20*L+3 := (subtract_steps n1.result pv.result).trans (by omega)
  have crk : rk.steps≤30*L+3 := (subtract_steps q1.result qr.result.remainder).trans (by omega)
  have cmul : mul.steps≤200*(L+1)^2 := (canonicalMultiply_steps rv.result qw.result).trans (by
    calc
      50*(rv.result.length+1)*(rv.result.length+qw.result.length+1)≤50*(L+1)*(2*(L+1)) := by gcongr; omega
      _ ≤200*(L+1)^2 := by nlinarith)
  have cout : out.steps≤40*L+3 := (add_steps mul.result rk.result).trans (by omega)
  change nw.steps+qw.steps+jw.steps+qr.steps+pv.steps+n1.steps+q1.steps+rv.steps+rk.steps+mul.steps+out.steps+12≤_
  unfold partnerCost
  nlinarith [Nat.zero_le ws.length]

theorem pointFormula_resources (fx fy : Formula) (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) :
    (pointFormula fx fy xs).result.width≤2048*(L+1) ∧
    (pointFormula fx fy xs).steps≤23000000*(xs.length+2048*(L+1)+1)^2 := by
  have hx := formula_resources fx xs L hL hv hw
  have hy := formula_resources fy xs L hL hv hw
  refine ⟨max_le hx.2.1 hy.2.1,?_⟩
  simp only [pointFormula]
  nlinarith [hx.2.2,hy.2.2,Nat.zero_le xs.length]

theorem prototypeCore_resources (kind : PrototypeKind) (a b tau w mu ell : RawRat) (L : ℕ) (hL : 1≤L)
    (ha : a.Valid) (hb : b.Valid) (ht : tau.Valid) (hw : w.Valid) (hm : mu.Valid) (he : ell.Valid)
    (hwa : a.width≤L) (hwb : b.width≤L) (hwt : tau.width≤L) (hww : w.width≤L) (hwm : mu.width≤L) (hwe : ell.width≤L) :
    (prototypeCore kind a b tau w mu ell).result.width≤2048*(L+1) ∧
    (prototypeCore kind a b tau w mu ell).steps≤23000000*(2048*(L+1)+7)^2 := by
  have hv : ∀x∈[a,b,tau,w,mu,ell],x.Valid := by simp [ha,hb,ht,hw,hm,he]
  have hwidth : ∀x∈[a,b,tau,w,mu,ell],x.width≤L := by simp [hwa,hwb,hwt,hww,hwm,hwe]
  have hol := pointFormula_resources .ordinaryX .ordinaryY [a,mu] L hL (by simp [ha,hm]) (by simp [hwa,hwm])
  have hor := pointFormula_resources .ordinaryX .ordinaryY [b,mu] L hL (by simp [hb,hm]) (by simp [hwb,hwm])
  have hrl := pointFormula_resources .leftRankX .leftRankY _ L hL hv hwidth
  have hrr := pointFormula_resources .rightRankX .rightRankY _ L hL hv hwidth
  have hlen : [a,b,tau,w,mu,ell].length=6 := rfl
  have hsum : 6+2048*(L+1)+1=2048*(L+1)+7 := by omega
  rw [hlen,hsum] at hrl hrr
  cases kind <;> simp only [prototypeCore]
  · refine ⟨hol.1,hol.2.trans ?_⟩
    simp only [List.length_cons,List.length_nil]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  · refine ⟨hor.1,hor.2.trans ?_⟩
    simp only [List.length_cons,List.length_nil]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  · exact hrl
  · exact hrr

def prototypeWidth (L : ℕ) : ℕ := 2048*(2048*(2*L+3)+1)
def prototypeCost (N n q L : ℕ) : ℕ := q*(n+3)+partnerCost N L+
  132*(L+1)^2+50000000*(prototypeWidth L+7)^2+20

theorem prototype_resources (kind : PrototypeKind) (ws : List Word) (n q W : ℕ)
    (mu tau : RawRat) (j ell L : ℕ) (hL : 4≤L)
    (hn : n+1≤L) (hq : q+1≤L) (hS : n*q+1≤L) (hW : W+1≤L) (hj : j+1≤L) (he : ell+1≤L)
    (hws : ∀w∈ws,w.length≤L) (hm : mu.Valid) (ht : tau.Valid) (hwm : mu.width≤L) (hwt : tau.width≤L) :
    (prototype kind ws n q W mu tau j ell).result.width≤prototypeWidth L ∧
    (prototype kind ws n q W mu tau j ell).steps≤prototypeCost ws.length n q L := by
  let s := natural (unaryMul n q).result
  let k := natural j
  let p := partner ws n q j
  let a := macroWord false s.result k.result
  let b := macroWord true s.result (naturalRaw p.result)
  let w := natural W
  let e := natural ell
  let out := prototypeCore kind a.result b.result tau w.result mu e.result
  have hsw : s.result.width≤L := by simpa only [s,unaryMul_result] using (natural_width (n*q)).trans hS
  have hkw : k.result.width≤L := (natural_width j).trans hj
  have hww : w.result.width≤L := (natural_width W).trans hW
  have hew : e.result.width≤L := (natural_width ell).trans he
  have hsv : s.result.Valid := natural_valid _
  have hkv : k.result.Valid := natural_valid _
  have hwv : w.result.Valid := natural_valid _
  have hev : e.result.Valid := natural_valid _
  have hp := partner_resources ws n q j L (by omega) hn hq hj hws
  change p.result.length≤2*L+1 ∧ p.steps≤partnerCost ws.length L at hp
  have hpw : (naturalRaw p.result).width≤2*L+2 := by rw [naturalRaw_width]; omega
  have hwa : ∀x∈[start false,k.result,s.result],x.width≤2*L+2 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    have hh := start_width false
    omega
  have hwb : ∀x∈[start true,naturalRaw p.result,s.result],x.width≤2*L+2 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    have hh := start_width true
    omega
  have ha := formula_resources .macro [start false,k.result,s.result] (2*L+2) (by omega)
    (by simp [start_valid,hsv,hkv]) hwa
  have hb := formula_resources .macro [start true,naturalRaw p.result,s.result] (2*L+2) (by omega)
    (by simp [start_valid,hsv,naturalRaw_valid]) hwb
  change a.result.Valid ∧ a.result.width≤2048*(2*L+3) ∧
    a.steps≤11000000*([start false,k.result,s.result].length+2048*(2*L+3)+1)^2 at ha
  change b.result.Valid ∧ b.result.width≤2048*(2*L+3) ∧
    b.steps≤11000000*([start true,naturalRaw p.result,s.result].length+2048*(2*L+3)+1)^2 at hb
  have ho := prototypeCore_resources kind a.result b.result tau w.result mu e.result (2048*(2*L+3))
    (by omega) ha.1 hb.1 ht hwv hm hev ha.2.1 hb.2.1 (by omega) (by omega) (by omega) (by omega)
  change out.result.width≤prototypeWidth L ∧ out.steps≤23000000*(prototypeWidth L+7)^2 at ho
  refine ⟨ho.1,?_⟩
  have hbig : 2048*(2*L+3)≤prototypeWidth L := by dsimp [prototypeWidth]; omega
  have ca : a.steps≤11000000*(prototypeWidth L+7)^2 := ha.2.2.trans (by
    simp only [List.length_cons,List.length_nil]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact coord_offset _ _ hbig)
  have cb : b.steps≤11000000*(prototypeWidth L+7)^2 := hb.2.2.trans (by
    simp only [List.length_cons,List.length_nil]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact coord_offset _ _ hbig)
  have cs : s.steps≤33*(L+1)^2 := by
    simpa only [s,unaryMul_result] using (natural_steps (n*q)).trans (show 33*(n*q+1)^2≤33*(L+1)^2 by gcongr; omega)
  have ck : k.steps≤33*(L+1)^2 := (natural_steps j).trans (by gcongr; omega)
  have cw : w.steps≤33*(L+1)^2 := (natural_steps W).trans (by gcongr; omega)
  have ce : e.steps≤33*(L+1)^2 := (natural_steps ell).trans (by gcongr; omega)
  change (unaryMul n q).steps+s.steps+k.steps+p.steps+a.steps+b.steps+w.steps+e.steps+out.steps+12≤_
  rw [unaryMul_steps]
  dsimp only [prototypeCost]
  omega

def prototypeInput (n q W : ℕ) (mu tau : RawRat) : ℕ := n*q+n+q+W+mu.width+tau.width+10
def tablesBudget (n q W L : ℕ) : ℕ := q*(n+3)+n*(30*(n+1)^2+2)+3*(n*q+1)^2+
  3*(W+1)^2+2*(n*q)*(W+1)*(prototypeCost n n q L+5)+W+30

theorem prototypeTables_steps (x : PermutationInput) (q W : ℕ) (mu tau : RawRat)
    (hm : mu.Valid) (ht : tau.Valid) :
    (prototypeTables x q W mu tau).steps≤tablesBudget x.n q W (prototypeInput x.n q W mu tau) := by
  let L := prototypeInput x.n q W mu tau
  let S := (unaryMul x.n q).result
  let js := finRangeRun S
  let es := finRangeRun (W-1)
  let ws := sourceWords x
  have hS : S=x.n*q := unaryMul_result x.n q
  have hlen : ws.result.length=x.n := sourceWords_length x
  have hp (kind : PrototypeKind) (j : Fin S) (ell : ℕ) (hell : ell<W ∨ ell=0) :
      (prototype kind ws.result x.n q W mu tau j.val ell).steps≤prototypeCost x.n x.n q L := by
    have h := (prototype_resources kind ws.result x.n q W mu tau j.val ell L
      (by dsimp [L,prototypeInput]; omega) (by dsimp [L,prototypeInput]; omega)
      (by dsimp [L,prototypeInput]; omega) (by dsimp [L,prototypeInput]; omega)
      (by dsimp [L,prototypeInput]; omega) (by have hj := j.isLt; dsimp [L,prototypeInput]; omega)
      (by dsimp [L,prototypeInput]; omega)
      (fun w hw => (sourceWords_width x w hw).trans (by dsimp [L,prototypeInput]; omega))
      hm ht (by dsimp [L,prototypeInput]; omega) (by dsimp [L,prototypeInput]; omega)).2
    simpa only [hlen] using h
  have hol := mapRun_steps (fun j : Fin S => prototype .ordinaryLeft ws.result x.n q W mu tau j.val 0)
    js.result (prototypeCost x.n x.n q L) (fun j _ => hp .ordinaryLeft j 0 (by simp))
  have hor := mapRun_steps (fun j : Fin S => prototype .ordinaryRight ws.result x.n q W mu tau j.val 0)
    js.result (prototypeCost x.n x.n q L) (fun j _ => hp .ordinaryRight j 0 (by simp))
  have hr (kind : PrototypeKind) (j : Fin S) := mapRun_steps
    (fun e : Fin (W-1) => prototype kind ws.result x.n q W mu tau j.val e.val) es.result
    (prototypeCost x.n x.n q L) (fun e _ => hp kind j e.val (Or.inl (by omega)))
  have hr' (kind : PrototypeKind) (j : Fin S) :
      (mapRun (fun e : Fin (W-1) => prototype kind ws.result x.n q W mu tau j.val e.val) es.result).steps≤
      (W-1)*(prototypeCost x.n x.n q L+2)+1 := by simpa only [es,finRangeRun_result,List.length_finRange] using hr kind j
  have hrl := mapRun_steps (fun j : Fin S => mapRun (fun e : Fin (W-1) => prototype .rankLeft ws.result x.n q W mu tau j.val e.val) es.result)
    js.result ((W-1)*(prototypeCost x.n x.n q L+2)+1) (fun j _ => hr' .rankLeft j)
  have hrr := mapRun_steps (fun j : Fin S => mapRun (fun e : Fin (W-1) => prototype .rankRight ws.result x.n q W mu tau j.val e.val) es.result)
    js.result ((W-1)*(prototypeCost x.n x.n q L+2)+1) (fun j _ => hr' .rankRight j)
  have hljs : js.result.length=S := by simp [js,finRangeRun_result]
  rw [hljs] at hol hor hrl hrr
  have hc := unaryMul_steps x.n q
  have hj := finRangeRun_steps S
  have he := finRangeRun_steps (W-1)
  have hws := sourceWords_steps x
  change js.steps≤3*(S+1)^2 at hj
  change es.steps≤3*(W-1+1)^2 at he
  change ws.steps≤x.n*(30*(x.n+1)^2+2)+1 at hws
  have he' : es.steps≤3*(W+1)^2 := he.trans (by gcongr; omega)
  change (unaryMul x.n q).steps+js.steps+es.steps+ws.steps+
    (mapRun (fun j : Fin S => prototype .ordinaryLeft ws.result x.n q W mu tau j.val 0) js.result).steps+
    (mapRun (fun j : Fin S => prototype .ordinaryRight ws.result x.n q W mu tau j.val 0) js.result).steps+
    (mapRun (fun j : Fin S => mapRun (fun e : Fin (W-1) => prototype .rankLeft ws.result x.n q W mu tau j.val e.val) es.result) js.result).steps+
    (mapRun (fun j : Fin S => mapRun (fun e : Fin (W-1) => prototype .rankRight ws.result x.n q W mu tau j.val e.val) es.result) js.result).steps+W+12≤_
  rw [hc]
  change _≤tablesBudget x.n q W L
  dsimp only [tablesBudget]
  have hgap : W-1≤W := by omega
  have hgapmul : (W-1)*(prototypeCost x.n x.n q L+2)≤W*(prototypeCost x.n x.n q L+2) := Nat.mul_le_mul_right _ hgap
  have hrow : S*((W-1)*(prototypeCost x.n x.n q L+2)+1+2)+1≤S*(W*(prototypeCost x.n x.n q L+2)+3)+1 :=
    row_increase S _ _ hgapmul
  have hrl' := hrl.trans hrow
  have hrr' := hrr.trans hrow
  conv at hol => rhs; rw [hS]
  conv at hor => rhs; rw [hS]
  conv at hrl' => rhs; rw [hS]
  conv at hrr' => rhs; rw [hS]
  conv at hj => rhs; rw [hS]
  nlinarith

#print axioms partner_resources
#print axioms pointFormula_resources
#print axioms prototypeCore_resources
#print axioms prototype_resources
#print axioms prototypeTables_steps
end Q4.Candidate.ConstructionBitGeometry
