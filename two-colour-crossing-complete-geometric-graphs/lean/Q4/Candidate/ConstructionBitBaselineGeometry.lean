import Q4.Candidate.ConstructionBitBaselineArithmetic
import Q4.Candidate.InsertionBitPredicates
import Q4.Candidate.ConstructionResourcesInteger

/-! Proper crossing on the actual stored coordinates. Four indexed point
reads and all four rational determinants are executed and charged. -/
namespace Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.CompleteDrawing Q4.Candidate.ConvexSeparation

def properCross (a b c d : RawPoint) : Run Bool :=
  let u := orientRun a b c
  let v := orientRun a b d
  let w := orientRun c d a
  let z := orientRun c d b
  let p := rawMul u.result v.result
  let q := rawMul w.result z.result
  let s := rawCompare p.result rawZero
  let t := rawCompare q.result rawZero
  ⟨s.result.1 && t.result.1,
    u.steps+v.steps+w.steps+z.steps+p.steps+q.steps+s.steps+t.steps+9⟩

theorem properCross_correct (a b c d : RawPoint)
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) (hd : d.Valid) :
    (properCross a b c d).result=true ↔ ProperCross a.decode b.decode c.decode d.decode := by
  have hu := orientRun_valid a b c ha hb hc
  have hv := orientRun_valid a b d ha hb hd
  have hw := orientRun_valid c d a hc hd ha
  have hz := orientRun_valid c d b hc hd hb
  simp only [properCross,Bool.and_eq_true,
    (rawCompare_correct _ _ (rawMul_valid _ _ hu hv) rawZero_valid).1,
    (rawCompare_correct _ _ (rawMul_valid _ _ hw hz) rawZero_valid).1,
    rawMul_decode,rawZero_decode,orientRun_correct _ _ _ ha hb hc,
    orientRun_correct _ _ _ ha hb hd,orientRun_correct _ _ _ hc hd ha,
    orientRun_correct _ _ _ hc hd hb,ProperCross]

def crossingBudget (L : ℕ) : ℕ := 400000*(16*L+12)^2

theorem properCross_steps (a b c d : RawPoint) (L : ℕ) (hL : 1≤L)
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) (hd : d.Valid)
    (wa : a.width≤L) (wb : b.width≤L) (wc : c.width≤L) (wd : d.width≤L) :
    (properCross a b c d).steps≤crossingBudget L := by
  have hu := orientRun_resources a b c L hL ha hb hc wa wb wc
  have hv := orientRun_resources a b d L hL ha hb hd wa wb wd
  have hw := orientRun_resources c d a L hL hc hd ha wc wd wa
  have hz := orientRun_resources c d b L hL hc hd hb wc wd wb
  have hp := rawMul_steps (orientRun a b c).result (orientRun a b d).result
  have hq := rawMul_steps (orientRun c d a).result (orientRun c d b).result
  have wp := rawMul_width (orientRun a b c).result (orientRun a b d).result
  have wq := rawMul_width (orientRun c d a).result (orientRun c d b).result
  have hs := rawCompare_steps (rawMul (orientRun a b c).result (orientRun a b d).result).result rawZero
  have ht := rawCompare_steps (rawMul (orientRun c d a).result (orientRun c d b).result).result rawZero
  rw [rawZero_width] at hs ht
  have hp' : (rawMul (orientRun a b c).result (orientRun a b d).result).steps≤500*(16*L+12)^2 :=
    hp.trans (by apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega)
  have hq' : (rawMul (orientRun c d a).result (orientRun c d b).result).steps≤500*(16*L+12)^2 :=
    hq.trans (by apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega)
  have hs' : (rawCompare (rawMul (orientRun a b c).result (orientRun a b d).result).result rawZero).steps≤1000*(16*L+12)^2 :=
    hs.trans (by apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega)
  have ht' : (rawCompare (rawMul (orientRun c d a).result (orientRun c d b).result).result rawZero).steps≤1000*(16*L+12)^2 :=
    ht.trans (by apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega)
  have hh : (8*L+12)^2≤(16*L+12)^2 := by gcongr; omega
  dsimp only [properCross,crossingBudget]
  nlinarith

structure PointStore where
  originals : List RawPoint
  frames : List RawPoint
  programs : List RawPoint

def PointStore.length (s : PointStore) : ℕ :=
  s.originals.length+s.frames.length+s.programs.length

def zeroPoint : RawPoint := (rawZero,rawZero)
def pointRead {O B P : ℕ} (s : PointStore) : Vertex O B P→Run RawPoint
  | .inl i => readList zeroPoint s.originals i.val
  | .inr (.inl i) => readList zeroPoint s.frames i.val
  | .inr (.inr i) => readList zeroPoint s.programs i.val

def PointStore.Valid {O B P : ℕ} (s : PointStore) : Prop :=
  ∀v : Vertex O B P,(pointRead s v).result.Valid
def PointStore.Width {O B P : ℕ} (s : PointStore) (L : ℕ) : Prop :=
  ∀v : Vertex O B P,(pointRead s v).result.width≤L
def PointStore.Realizes {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) : Prop :=
  ∀v : Vertex O B P,(pointRead s v).result.decode=point ys ts rs v

theorem pointRead_steps {O B P : ℕ} (s : PointStore) (v : Vertex O B P) :
    (pointRead s v).steps≤s.length+1 := by
  rcases v with i | (i | i)
  all_goals
    dsimp only [pointRead]
    apply (readList_steps _ _ _).trans
    dsimp only [PointStore.length]
    omega

def crossRead {O B P : ℕ} (s : PointStore) (e f : Edge O B P) : Run Bool :=
  let a := pointRead s (endpoints e).1
  let b := pointRead s (endpoints e).2
  let c := pointRead s (endpoints f).1
  let d := pointRead s (endpoints f).2
  let r := properCross a.result b.result c.result d.result
  ⟨r.result,a.steps+b.steps+c.steps+d.steps+r.steps+5⟩

theorem crossRead_correct {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (e f : Edge O B P) :
    (crossRead s e f).result=true ↔ Cross ys ts rs e f := by
  dsimp only [PointStore.Realizes] at hr
  simpa only [crossRead,Cross,hr] using properCross_correct
    (pointRead s (endpoints e).1).result (pointRead s (endpoints e).2).result
    (pointRead s (endpoints f).1).result (pointRead s (endpoints f).2).result
    (hv _) (hv _) (hv _) (hv _)

theorem crossRead_steps {O B P : ℕ} (s : PointStore) (e f : Edge O B P)
    (L : ℕ) (hL : 1≤L) (hv : s.Valid (O:=O) (B:=B) (P:=P))
    (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    (crossRead s e f).steps≤4*s.length+crossingBudget L+9 := by
  have ha := pointRead_steps s (endpoints e).1
  have hb := pointRead_steps s (endpoints e).2
  have hc := pointRead_steps s (endpoints f).1
  have hd := pointRead_steps s (endpoints f).2
  have ht := properCross_steps
    (pointRead s (endpoints e).1).result (pointRead s (endpoints e).2).result
    (pointRead s (endpoints f).1).result (pointRead s (endpoints f).2).result
    L hL (hv _) (hv _) (hv _) (hv _) (hw _) (hw _) (hw _) (hw _)
  dsimp only [crossRead]
  omega

def atomRun {O B P : ℕ} (s : PointStore) (e f : Edge O B P) (c d : Bool) : Run SignedWord :=
  let r := crossRead s e f
  ⟨if r.result && (c==d) then signedOne else signedZero,r.steps+2⟩

theorem atomRun_decode {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (e f : Edge O B P) (c d : Bool) :
    (atomRun s e f c d).result.decode=ConstructionResourcesInteger.atom ys ts rs e f c d := by
  have h := crossRead_correct s ys ts rs hv hr e f
  dsimp only [atomRun,ConstructionResourcesInteger.atom]
  simp only [Bool.and_eq_true,beq_iff_eq,h]
  split_ifs <;> rfl

theorem atomRun_width {O B P : ℕ} (s : PointStore) (e f : Edge O B P) (c d : Bool) :
    (atomRun s e f c d).result.width≤1 := by
  dsimp only [atomRun]; split_ifs <;> decide

theorem atomRun_steps {O B P : ℕ} (s : PointStore) (e f : Edge O B P) (c d : Bool)
    (L : ℕ) (hL : 1≤L) (hv : s.Valid (O:=O) (B:=B) (P:=P))
    (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    (atomRun s e f c d).steps≤4*s.length+crossingBudget L+11 := by
  have ht := crossRead_steps s e f L hL hv hw
  dsimp only [atomRun]
  omega

end Q4.Candidate.ConstructionBitBaseline

#print axioms Q4.Candidate.ConstructionBitBaseline.properCross_correct
#print axioms Q4.Candidate.ConstructionBitBaseline.properCross_steps
#print axioms Q4.Candidate.ConstructionBitBaseline.atomRun_decode
#print axioms Q4.Candidate.ConstructionBitBaseline.atomRun_steps
