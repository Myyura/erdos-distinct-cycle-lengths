import Q4.Candidate.ConstructionBitRecipeArithmetic

/-! A cached binary rank scan. Each prefix is evaluated once, and all weights
come from an explicit finite word table. List reads and copies are counted. -/
namespace Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.BinaryWordArithmetic

def copyWord : Word → Run Word
  | [] => ⟨[],1⟩
  | b::bs => let r := copyWord bs; ⟨b::r.result,r.steps+1⟩

theorem copyWord_result (w : Word) : (copyWord w).result=w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [copyWord,ih]

theorem copyWord_steps (w : Word) : (copyWord w).steps=w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [copyWord,ih]

def appendOne : List Word → Word → Run (List Word)
  | [],w => let c := copyWord w; ⟨[c.result],c.steps+1⟩
  | x::xs,w =>
    let c := copyWord x
    let r := appendOne xs w
    ⟨c.result::r.result,c.steps+r.steps+1⟩

theorem appendOne_result (ws : List Word) (w : Word) : (appendOne ws w).result=ws++[w] := by
  induction ws with
  | nil => simp [appendOne,copyWord_result]
  | cons x xs ih => simp [appendOne,copyWord_result,ih]

theorem appendOne_steps (ws : List Word) (w : Word) (L : ℕ)
    (hs : ∀x∈ws,x.length≤L) (hw : w.length≤L) :
    (appendOne ws w).steps≤(ws.length+1)*(L+2) := by
  induction ws with
  | nil => simp [appendOne,copyWord_steps]; omega
  | cons x xs ih =>
    have hx := hs x (by simp)
    have ht := ih (fun y hy => hs y (by simp [hy]))
    simp only [appendOne,copyWord_steps,List.length_cons]
    nlinarith

structure RankState where
  target : Word
  cumulative : Word
  counts : List Word
  deriving Repr

def weightValue (ws : List Word) (i : ℕ) : ℕ := value (readWord ws i).result

def scan (slope : Word) (ws : List Word) : ℕ → Run RankState
  | 0 => ⟨⟨[],[],[]⟩,1⟩
  | n+1 =>
    let old := scan slope ws n
    let w := readWord ws n
    let target := add old.result.target slope
    let count := copiesRun old.result.cumulative target.result w.result
    let delta := canonicalMultiply w.result count.result
    let cumulative := add old.result.cumulative delta.result
    let counts := appendOne old.result.counts count.result
    ⟨⟨target.result,cumulative.result,counts.result⟩,
      old.steps+w.steps+target.steps+count.steps+delta.steps+cumulative.steps+counts.steps+8⟩

theorem scan_value (slope : Word) (ws : List Word) (n : ℕ) :
    value (scan slope ws n).result.target=value slope*n ∧
    (value (scan slope ws n).result.cumulative,(scan slope ws n).result.counts.map value)=
      ComputedRecipe.rankScan (value slope) (weightValue ws) n := by
  induction n with
  | zero => simp [scan,value,ComputedRecipe.rankScan]
  | succ n ih =>
    simp only [scan,add_value,canonicalMultiply_value,copiesRun_value,appendOne_result,List.map_append,List.map_singleton]
    constructor
    · rw [ih.1]; ring
    · rw [ComputedRecipe.rankScan,←ih.2]
      simp only [ih.1,weightValue]
      congr 2

theorem scan_count_length (slope : Word) (ws : List Word) (n : ℕ) :
    (scan slope ws n).result.counts.length=n := by
  have hh := congrArg (fun x : ℕ×List ℕ => x.2.length) (scan_value slope ws n).2
  simpa only [List.length_map,ComputedRecipe.rankScan_length] using hh

theorem scan_width (slope : Word) (ws : List Word) (n L : ℕ)
    (hs : slope.length≤L) (hw : ∀w∈ws,w.length≤L) :
    (scan slope ws n).result.target.length≤(n+1)*(L+5) ∧
    (scan slope ws n).result.cumulative.length≤(n+1)*(L+5) ∧
    ∀w∈(scan slope ws n).result.counts,w.length≤(n+1)*(L+5) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    let old := scan slope ws n
    let w := readWord ws n
    let target := add old.result.target slope
    let count := copiesRun old.result.cumulative target.result w.result
    let delta := canonicalMultiply w.result count.result
    have lw : w.result.length≤L := readWord_length ws n L hw
    have lt : target.result.length≤(n+1)*(L+5)+1 := (add_length _ _).trans (by
      have hL : L≤(n+1)*(L+5) := by nlinarith
      exact Nat.add_le_add_right (max_le ih.1 (hs.trans hL)) _)
    have lc : count.result.length≤(n+1)*(L+5)+4 := (copiesRun_length _ _ _).trans (by
      have hcum : old.result.cumulative.length≤(n+1)*(L+5) := ih.2.1
      omega)
    have ld : delta.result.length≤(n+1)*(L+5)+L+4 := (canonicalMultiply_length _ _).trans (by omega)
    have ln := add_length old.result.cumulative delta.result
    change target.result.length≤_ ∧ (add old.result.cumulative delta.result).result.length≤_ ∧
      ∀v∈(appendOne old.result.counts count.result).result,v.length≤_
    refine ⟨lt.trans (by nlinarith),ln.trans (by
      have hcum : old.result.cumulative.length≤(n+1)*(L+5) := ih.2.1
      have hh : max old.result.cumulative.length delta.result.length≤(n+1)*(L+5)+L+4 := max_le (by omega) ld
      nlinarith),?_⟩
    intro v hv
    rw [appendOne_result,List.mem_append,List.mem_singleton] at hv
    rcases hv with hv|rfl
    · exact (ih.2.2 v hv).trans (by nlinarith)
    · exact lc.trans (by nlinarith)

def scanStepBound (N L tableLength : ℕ) : ℕ :=
  10000*((N+1)*(L+5)+3)^2+(N+1)*((N+1)*(L+5)+2)+tableLength+20

theorem scan_steps (slope : Word) (ws : List Word) (n N L : ℕ)
    (hn : n≤N) (hs : slope.length≤L) (hw : ∀w∈ws,w.length≤L) :
    (scan slope ws n).steps≤n*scanStepBound N L ws.length+1 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have hi := ih (by omega)
    let old := scan slope ws n
    let w := readWord ws n
    let target := add old.result.target slope
    let count := copiesRun old.result.cumulative target.result w.result
    let delta := canonicalMultiply w.result count.result
    let cumulative := add old.result.cumulative delta.result
    let W := (N+1)*(L+5)
    have hold := scan_width slope ws n L hs hw
    have hnew := scan_width slope ws (n+1) L hs hw
    have hlim : (n+1)*(L+5)≤W := Nat.mul_le_mul_right _ (by omega)
    have hlim' : (n+1+1)*(L+5)≤W := Nat.mul_le_mul_right _ (by omega)
    have hL : L≤W := by dsimp [W]; nlinarith
    have lo : old.result.target.length≤W := hold.1.trans hlim
    have lr : old.result.cumulative.length≤W := hold.2.1.trans hlim
    have lw : w.result.length≤W := (readWord_length ws n L hw).trans hL
    have lt : target.result.length≤W := hnew.1.trans hlim'
    have lc : count.result.length≤W := by
      apply (hnew.2.2 count.result ?_).trans hlim'
      change count.result∈(appendOne old.result.counts count.result).result
      simp [appendOne_result]
    have ld : delta.result.length≤2*W := (canonicalMultiply_length _ _).trans (by omega)
    have st := add_steps old.result.target slope
    have sc := copiesRun_steps old.result.cumulative target.result w.result W lr lt lw
    have sd := canonicalMultiply_steps w.result count.result
    have sr := add_steps old.result.cumulative delta.result
    have sa := appendOne_steps old.result.counts count.result W
      (fun v hv => (hold.2.2 v hv).trans hlim) lc
    have sw := readWord_steps ws n
    rw [scan_count_length] at sa
    have sdd : delta.steps≤50*(W+1)*(2*W+1) :=
      sd.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    change old.steps+w.steps+target.steps+count.steps+delta.steps+cumulative.steps+
      (appendOne old.result.counts count.result).steps+8≤_
    change old.steps≤_ at hi
    change target.steps≤_ at st
    change count.steps≤_ at sc
    change cumulative.steps≤_ at sr
    change w.steps≤_ at sw
    have he : scanStepBound N L ws.length=10000*(W+3)^2+(N+1)*(W+2)+ws.length+20 := rfl
    rw [he] at hi ⊢
    have hna : (n+1)*(W+2)≤(N+1)*(W+2) := Nat.mul_le_mul_right _ (by omega)
    nlinarith

#print axioms scan_value
#print axioms scan_count_length
#print axioms scan_width
#print axioms scan_steps
#print axioms appendOne_result
#print axioms appendOne_steps
end Q4.Candidate.ConstructionBitRecipe
