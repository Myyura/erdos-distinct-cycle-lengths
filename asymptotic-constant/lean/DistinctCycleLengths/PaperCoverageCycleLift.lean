module
public import DistinctCycleLengths.RateTest
public import DistinctCycleLengths.MeshBoundedBlocks

/-! A single map for a rounded sample preserves lengths, injects its
cycles and preserves the binary rank of every subfamily simultaneously. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Mesh
open Finset EarCount Subdivision BlockSplit
open scoped Classical
set_option backward.isDefEq.respectTransparency false

structure RankedCycleMap {a b m n : ℕ} (H : Edges a b) (w : Fin a→ℕ) (G : Edges m n) (x : Fin m→ℕ) where
  edgeSet : ↥(cycles H) ↪ ↥(cycles G)
  length : ∀ s, ∑ e∈(edgeSet s).val,x e = ∑ e∈s.val,w e
  rank : ∀ {p : ℕ} (s : Fin p→↥(cycles H)),binaryRank (fun j => (edgeSet (s j)).val)=binaryRank (fun j => (s j).val)

variable {a b m n h l : ℕ} {H : Edges a b} {G : Edges m n} {J : Edges h l}
variable {v : Fin a→ℕ} {w : Fin m→ℕ} {x : Fin h→ℕ}
def RankedCycleMap.trans (L : RankedCycleMap H v G w) (R : RankedCycleMap G w J x) : RankedCycleMap H v J x where
  edgeSet := L.edgeSet.trans R.edgeSet
  length s := (R.length _).trans (L.length s)
  rank s := (R.rank (L.edgeSet ∘ s)).trans (L.rank s)

def RankedCycleMap.encoded (G : Edges m n) (x : Fin m→ℕ) {A U} (h : Inside G A U) :
    RankedCycleMap (encoded G h) (x ∘ edgeEmbedding A) G x where
  edgeSet := ⟨fun s => ⟨s.val.map (edgeEmbedding A),encoded_cycle G h s.property⟩,
    fun _ _ eq => Subtype.ext (map_injective _ (congrArg Subtype.val eq))⟩
  length _ := sum_map ..
  rank s := embedding_rank (fun j => (s j).val) (edgeEmbedding A)

def rounded_cycle_map (G : Edges m n) (x : Fin m→ℕ) (F Z : Finset (Fin m))
    (ind : Independent G F) (sub : F⊆Z) (d : Fin (Fintype.card (PosEdges Z))→ℕ)
    (zero : ∀e∈F,x e=0) (size : ∀i,d i+1=positiveWeight x Z i) :
    RankedCycleMap (unitGraph (quotientCode G F Z) d) (fun _ => 1) G x := by
  let H := quotientCode G F Z
  let e := labelledCycleEquiv H d
  let read (s : ↥(cycles (unitGraph H d))) := (e.symm s).val
  let pos s := retained Z (read s)
  have even (s) : QuotientEven G F (pos s) :=
    ⟨quotient_disjoint F Z sub _,(quotient_circuit G F Z (e.symm s).property).2.1⟩
  let lift (s) : ↥(cycles G) := ⟨forestLift G F (pos s),forestLift_cycle ind (even s).1 (quotient_circuit G F Z (e.symm s).property)⟩
  have inj : Function.Injective lift := by
    intro u v eq
    apply e.symm.injective
    apply Subtype.ext
    exact map_injective _ (forestLift_inj (even u) (even v) (congrArg Subtype.val eq))
  refine ⟨⟨lift,inj⟩,?_,?_⟩
  · intro s
    have len := labelledCycle_length H d (e.symm s)
    change (e (e.symm s)).val.card = _ at len
    rw [e.apply_symm_apply] at len
    change (∑ i∈forestLift G F (pos s),x i) = _
    rw [forestLift_length (even s) x zero]
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,len,size]
    simp [pos,read,retained,positiveWeight]
  · intro p s
    have recover (j) : (s j).val = (Subdivision.lift d (read (s j))).map (Fintype.equivFin (Seg d)).toEmbedding :=
      (congrArg Subtype.val (e.apply_symm_apply (s j))).symm
    calc
      _ = binaryRank (fun j => pos (s j)) := forest_contraction_rank ind _ (fun j => even (s j))
      _ = binaryRank (fun j => read (s j)) := embedding_rank _ _
      _ = binaryRank (fun j => Subdivision.lift d (read (s j))) := (subdivision_rank _ d).symm
      _ = _ := by simp_rw [recover]; exact (embedding_rank _ _).symm

theorem sample_ranked_rows (G : Edges m n) (x : Fin m→ℕ) {k : ℕ}
    (hk : 0<k) (hn : 0<n) (bounded : BoundedBlocks G k) :
    ∃ z : MeshBlock k→ℕ,(∀b,0<z b → Nonempty (RankedCycleMap b.val.2.2 (fun _ => 1) G x)) ∧
      (∀j,load z j≤roundedSlot G x (j.val+1)) ∧
      2*k*(m+1-n)+edgeBill z≤(∑ e,x e)+2*k*(rankBill z+roundedSlot G x 0) := by
  apply sample_rows_bounded_supported G x hk hn bounded (fun H => Nonempty (RankedCycleMap H (fun _ => 1) G x))
  intro A U h F Z ind sub d zero size S V h'
  exact ⟨((RankedCycleMap.encoded _ (fun _ => 1) h').trans (rounded_cycle_map _ _ F Z ind sub d zero size)).trans (RankedCycleMap.encoded G x h)⟩

end DistinctCycleLengths.Mesh
