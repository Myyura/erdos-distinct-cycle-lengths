module
public import DistinctCycleLengths.V2FixedBitSlice
public import DistinctCycleLengths.MeshCatalog
public import Mathlib.Data.Nat.Bits

/-! Every genuine cycle survives a verified cut column. A deleted
nonempty candidate has occupied endpoints on each side of a vertex
cut and its selected edges never cross the cut. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open Finset Mesh

def labelled {m n : Nat} (g : Edges m n) (col : Fin m → Nat) : List Arc :=
  List.ofFn (fun e => ⟨(g e).1.val,(g e).2.val,col e⟩)

theorem union_bit {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (unions f xs).testBit k = true ↔ ∃ x∈xs,(f x).testBit k = true := by
  induction xs with
  | nil => simp [unions]
  | cons x xs ih => simp [unions,Nat.testBit_or,ih]

private theorem label_bit {m n : Nat} (g : Edges m n) (col : Fin m → Nat)
    (f : Arc → Nat) (k : Nat) :
    (unions f (labelled g col)).testBit k = true ↔
      ∃ e : Fin m, (f ⟨(g e).1.val,(g e).2.val,col e⟩).testBit k = true := by
  rw [union_bit]
  simp only [labelled,List.mem_ofFn]
  constructor
  · rintro ⟨x,⟨e,rfl⟩,h⟩; exact ⟨e,h⟩
  · rintro ⟨e,h⟩; exact ⟨_,⟨e,rfl⟩,h⟩

theorem cycle_kept {m n : Nat} (g : Edges m n) (col : Fin m → Nat)
    (S : Finset (Fin m)) (hc : S∈cycles g) (ss : Array Nat) (k cap : Nat)
    (live : cap.testBit k = true) (bits : ∀e, (col e).testBit k = true ↔ e∈S) :
    (keep cap (labelled g col) ss).testBit k = true := by
  have memo := (mem_filter.mp hc).2
  simp only [isCycleSet,Bool.and_eq_true,connectedOn,decide_eq_true_eq] at memo
  have existsEdge : S.Nonempty := by
    by_contra empty
    have nil := Finset.not_nonempty_iff_eq_empty.mp empty
    simpa [nil,support] using memo.1.1
  obtain ⟨e0,sel⟩ := existsEdge
  have nz : (hasEdge (labelled g col)).testBit k = true :=
    (label_bit g col Arc.bits k).mpr ⟨e0,(bits e0).mpr sel⟩
  let A := (univ : Finset (Fin n)).filter (fun v => (flag ss v.val).testBit k)
  have shore (v : Fin n) : v∈A ↔ (flag ss v.val).testBit k=true := by simp [A]
  have cross (i : (inside (labelled g col) ss).testBit k=true)
      (o : (outside cap (labelled g col) ss).testBit k=true) :
      (crossing (labelled g col) ss).testBit k=true := by
    obtain ⟨e,he⟩ := (label_bit g col _ k).mp i
    obtain ⟨f,hf⟩ := (label_bit g col _ k).mp o
    change ((col e) &&& flag ss (g e).1.val).testBit k=true at he
    change ((col f) &&& (cap ^^^ flag ss (g f).1.val)).testBit k=true at hf
    simp only [Nat.testBit_and,Bool.and_eq_true] at he
    simp only [Nat.testBit_and,Nat.testBit_xor,live,Bool.true_xor,Bool.not_eq_true',Bool.and_eq_true] at hf
    have memE : (g e).1∈support g S := mem_union_left _ (mem_image_of_mem _ ((bits e).mp he.1))
    have memF : (g f).1∈support g S := mem_union_left _ (mem_image_of_mem _ ((bits f).mp hf.1))
    have inA := (shore _).mpr he.2
    have notA : (g f).1∉A := by intro h; simp [(shore _).mp h] at hf
    obtain ⟨z,zs,_,_,op⟩ := memo.1.2 A ⟨_,mem_inter.mpr ⟨memE,inA⟩⟩ ⟨_,mem_sdiff.mpr ⟨memF,notA⟩⟩
    apply (label_bit g col _ k).mpr
    refine ⟨z,?_⟩
    change ((col z) &&& (flag ss (g z).1.val ^^^ flag ss (g z).2.val)).testBit k=true
    simp only [Nat.testBit_and,Nat.testBit_xor,(bits z).mpr zs,Bool.true_and]
    rw [shore,shore] at op
    revert op
    cases (flag ss (g z).1.val).testBit k <;> cases (flag ss (g z).2.val).testBit k <;> decide
  simp only [keep,Nat.testBit_xor,Nat.testBit_and,nz,live,Bool.true_and]
  generalize h1 : (inside (labelled g col) ss).testBit k = x at *
  generalize h2 : (outside cap (labelled g col) ss).testBit k = y at *
  generalize h3 : (crossing (labelled g col) ss).testBit k = z at *
  revert cross
  cases x <;> cases y <;> cases z <;> decide

end DistinctCycleLengths.FixedBitSlice
