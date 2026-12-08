import Q4.Candidate.RadiusBitRuntime

/-! The actual common-radius computation followed by the actual grid search.
Both consume finite raw-coordinate tables; the result and all cost bounds
refer to this composed evaluator. -/
namespace Q4.Candidate.ConstructionBitPlacement
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.RadiusBitRuntime Q4.Candidate.ConvexSeparation
open Q4.Candidate.UniformInsertion Q4.Candidate.OrientationPreservation

def run (base proto : List RawPoint) : Run (Option (List RawPoint)) :=
  let d := radius base proto
  let b := lengthRun base
  let p := lengthRun proto
  let size := unaryAdd b.result p.result
  let out := batch size.result d.result base proto
  ⟨out.result,d.steps+b.steps+p.steps+size.steps+out.steps+5⟩

theorem run_decode (base proto : List RawPoint)
    (hb : ∀p∈base,p.Valid) (hp : ∀p∈proto,p.Valid)
    (hnd : (base.map RawPoint.decode).Nodup) :
    (run base proto).result.map (List.map RawPoint.decode)=
      (EffectiveInsertion.batch (base.length+proto.length)
        (constructionRadius (base.map RawPoint.decode).toFinset (proto.map RawPoint.decode).toFinset)
        (base.map RawPoint.decode).toFinset (proto.map RawPoint.decode)).1 := by
  simp only [run,lengthRun_result,unaryAdd_result]
  rw [batch_decode _ _ _ _ (radius_valid base proto hb hp) hb hp,
    radius_decode base proto hb hp hnd]

theorem run_correct (base proto : List RawPoint)
    (hb : ∀p∈base,p.Valid) (hp : ∀p∈proto,p.Valid)
    (hnd : (base.map RawPoint.decode).Nodup)
    (hgp : GeneralPosition (base.map RawPoint.decode).toFinset)
    (hproto : ∀p∈proto,phi p.decode<0 ∧ |p.decode.2|<2) :
    ∃ps, (run base proto).result=some ps ∧ ps.length=proto.length ∧
      (ps.map RawPoint.decode).Nodup ∧ (∀p∈ps,p.decode∉(base.map RawPoint.decode).toFinset) ∧
      GeneralPosition ((base.map RawPoint.decode).toFinset∪(ps.map RawPoint.decode).toFinset) ∧
      List.Forall₂ (Placed (base.length+proto.length) (radius base proto).result.decode)
        (proto.map RawPoint.decode) (ps.map RawPoint.decode) := by
  have hd := run_decode base proto hb hp hnd
  obtain ⟨qs,hq,hlen,hqnd,hout,hgen,hplaced,_⟩ :=
    EffectiveInsertion.common_radius_batch (base.length+proto.length)
      (base.map RawPoint.decode).toFinset (proto.map RawPoint.decode)
      (by rw [List.toFinset_card_of_nodup hnd,List.length_map,List.length_map]) hgp (by
        intro p hp'
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp'
        exact hproto r hr)
  rw [hq] at hd
  cases he : (run base proto).result with
  | none => simp [he] at hd
  | some ps =>
    have hdec : ps.map RawPoint.decode=qs := by simpa [he] using hd
    refine ⟨ps,rfl,?_,?_,?_,?_,?_⟩
    · simpa [←hdec] using hlen
    · simpa [hdec] using hqnd
    · intro p hp'
      exact hout p.decode (hdec ▸ List.mem_map.mpr ⟨p,hp',rfl⟩)
    · simpa [hdec] using hgen
    · rw [radius_decode base proto hb hp hnd,hdec]
      exact hplaced

def outputWidth (b p L : ℕ) : ℕ := coordinateWidth (radiusWidth b L) (gridSide (b+p))
def totalBudget (b p L : ℕ) : ℕ :=
  radiusBudget b p L+10000000000000000*(b+p+radiusWidth b L+1)^11+10*(b+p+1)

theorem run_resources (base proto : List RawPoint) (L : ℕ) (hL : 1≤L)
    (hb : ∀p∈base,p.Valid) (hp : ∀p∈proto,p.Valid)
    (hwb : ∀p∈base,p.width≤L) (hwp : ∀p∈proto,p.width≤L) :
    (run base proto).steps≤totalBudget base.length proto.length L ∧
    ∀ps, (run base proto).result=some ps →
      (∀p∈ps,p.Valid) ∧ (∀p∈ps,p.width≤outputWidth base.length proto.length L) := by
  have hd := radius_valid base proto hb hp
  have hr := radius_resources base proto L hL hb hp hwb hwp
  have hLr : L≤radiusWidth base.length L := by dsimp [radiusWidth]; nlinarith
  have hwbr : ∀p∈base,p.width≤radiusWidth base.length L := fun p hp => (hwb p hp).trans hLr
  have hwpr : ∀p∈proto,p.width≤radiusWidth base.length L := fun p hp => (hwp p hp).trans hLr
  have hs := batch_steps_polynomial (base.length+proto.length) (radius base proto).result base proto
    (radiusWidth base.length L) (base.length+proto.length+radiusWidth base.length L+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) hd hb hp hwbr hwpr hr.1
  constructor
  · simp only [run,lengthRun_result,unaryAdd_result,lengthRun_steps,unaryAdd_steps,totalBudget]
    omega
  · intro ps hps
    simp only [run,lengthRun_result,unaryAdd_result] at hps
    exact ⟨batch_output_valid _ _ _ _ ps hd hp hps,
      batch_output_width _ _ _ _ ps (radiusWidth base.length L) hd hp hr.1 hwpr hps⟩

#print axioms run_decode
#print axioms run_correct
#print axioms run_resources
end Q4.Candidate.ConstructionBitPlacement
