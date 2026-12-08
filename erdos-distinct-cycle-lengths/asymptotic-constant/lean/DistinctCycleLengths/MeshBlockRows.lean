module

public import DistinctCycleLengths.MeshBlockEmbed
public import DistinctCycleLengths.MeshEarCount

/-! Pack all profitable block leaves of a bounded-cycle unit graph into
the finite catalogue, preserving each occupied integer slot. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.BlockSplit
open Finset Subdivision EarCount
open scoped BigOperators Classical
noncomputable section
variable {m n k : ℕ} {G : Edges m n}

def selected (G : Edges m n) (A : Finset (Fin m)) (j : ℕ) :=
  (cycles G).filter (fun s => s ⊆ A ∧ s.card = j)

private theorem leaf_counts {A : Finset (Fin m)} {U : Finset (Fin n)} (inside : Inside G A U) (j : ℕ) :
    cycleCount (encoded G inside) j ≤ (selected G A j).card ∧
      (cycles (encoded G inside)).card ≤ (cycles G).card := by
  let e := edgeEmbedding A
  have sub (s : Finset (Fin A.card)) : s.map e ⊆ A := by
    intro i hi; obtain ⟨a,-,rfl⟩ := mem_map.mp hi
    exact (A.equivFin.symm a).property
  let lift (s : ↥(cycles (encoded G inside))) : ↥(cycles G) := ⟨s.val.map e,encoded_cycle G inside s.property⟩
  let lift' (s : ↥((cycles (encoded G inside)).filter (fun s => s.card=j))) : ↥(selected G A j) :=
    ⟨s.val.map e, mem_filter.mpr ⟨encoded_cycle G inside (mem_filter.mp s.property).1,
      sub _,(card_map ..).trans (mem_filter.mp s.property).2⟩⟩
  have inj : Function.Injective lift := fun a b h => Subtype.ext (map_injective e (congrArg Subtype.val h))
  have inj' : Function.Injective lift' := fun a b h => Subtype.ext (map_injective e (congrArg Subtype.val h))
  exact ⟨by simpa only [cycleCount,Fintype.card_coe] using Fintype.card_le_of_injective lift' inj',
    by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift inj⟩

def load (z : MeshBlock k → ℕ) (j : Fin (4*k^2)) := ∑ b, z b * multiplicity b j
def edgeBill (z : MeshBlock k → ℕ) := ∑ b, z b * blockEdges b
def rankBill (z : MeshBlock k → ℕ) := ∑ b, z b * blockRank b

private theorem disjoint_slots {A B : Finset (Fin m)} (d : Disjoint A B) (j : ℕ) :
    (selected G A j).card + (selected G B j).card ≤ (selected G (A ∪ B) j).card := by
  have na : Disjoint (selected G A j) (selected G B j) := disjoint_left.mpr fun s ha hb => by
    obtain ⟨hc,ha,-⟩ := mem_filter.mp ha
    have sub := (mem_filter.mp hb).2.1
    obtain ⟨e,he⟩ := ((mem_cycles_iff G s).mp hc).1.1
    exact disjoint_left.mp d (ha he) (sub he)
  rw [← card_union_of_disjoint na]
  apply card_le_card
  intro s hs
  rcases mem_union.mp hs with ha|hb
  · obtain ⟨hc,ha,hj⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hc,ha.trans subset_union_left,hj⟩
  · obtain ⟨hc,hb,hj⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hc,hb.trans subset_union_right,hj⟩

theorem rows_of_split_supported (P : ∀ {m n : ℕ}, Edges m n → Prop)
    (allow : ∀ {A U} (h : Inside G A U), P (encoded G h)) (hk : 0 < k) (hq : (cycles G).card ≤ k^2)
    {A : Finset (Fin m)} {U : Finset (Fin n)} (pieces : Decomposition G A U) :
    ∃ z : MeshBlock k → ℕ, (∀ b, 0 < z b → P b.val.2.2) ∧ (∀ j, load z j ≤ (selected G A (j.val+1)).card) ∧
      2*k*(A.card+1-U.card) + edgeBill z ≤ A.card + 2*k*rankBill z := by
  induction pieces with
  | @trivial A U hz =>
    exact ⟨0,by simp,by simp [load],by simp [hz,edgeBill,rankBill]⟩
  | @block A U inside raw =>
    let m' := A.card
    let n' := U.card
    let r := m'+1-n'
    by_cases pay : m' < 2*k*r
    · let H := encoded G inside
      have bh : isCyclicBlock H = true := encoded_block G inside raw
      have q : (cycles H).card ≤ k^2 := (leaf_counts inside 0).2.trans hq
      have triangular := cyclic_block_cycle_count H bh
      change r*(r+1)/2 ≤ (cycles H).card at triangular
      have bound : r ≤ 2*k := by
        by_contra! hn
        have hh : r*(r+1) < 2*(k^2+1) := by omega
        nlinarith [Nat.mul_self_le_mul_self hn]
      have em : m' < 4*k^2+1 := by
        nlinarith [Nat.mul_le_mul_left (2*k) bound]
      have nv : n' < 4*k^2+2 := by
        have pos : 0 < r := Nat.pos_of_ne_zero (fun eq => by simp [eq] at pay)
        dsimp [r] at pos
        omega
      let c : BlockCode k := ⟨⟨m',em⟩,⟨n',nv⟩,H⟩
      have qpos : 0 < (cycles H).card := by
        have rp : 0 < r := Nat.pos_of_ne_zero (fun eq => by simp [eq] at pay)
        have hs : 1 ≤ r*(r+1)/2 := by
          have h : 2 ≤ r*(r+1) := by nlinarith [Nat.mul_self_le_mul_self rp]
          omega
        omega
      obtain ⟨s,hs⟩ := card_pos.mp qpos
      have sl := card_le_univ s
      change s.card ≤ Fintype.card (Fin m') at sl
      rw [Fintype.card_fin] at sl
      have sp := cycle_size_pos hs
      let j : Fin (4*k^2) := ⟨s.card-1,by omega⟩
      have use : 0 < cycleCount H (j.val+1) :=
        card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,by dsimp [j]; omega⟩⟩
      have cat : c ∈ catalogue k := mem_filter.mpr ⟨mem_univ _,by
        simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨⟨bh,q⟩,j,use⟩⟩
      let b : MeshBlock k := ⟨c,cat⟩
      let z (i : MeshBlock k) : ℕ := if b=i then 1 else 0
      have eval (f : MeshBlock k → ℕ) : (∑ i, z i * f i) = f b := by simp [z,ite_mul]
      refine ⟨z,?_,fun slot => ?_,?_⟩
      · intro i hi
        by_cases eq : b=i
        · subst i; exact allow inside
        · simp [z,eq] at hi
      · rw [load,eval]; exact (leaf_counts inside _).1
      · rw [edgeBill,rankBill,eval,eval]
        change 2*k*r + m' ≤ m' + 2*k*r
        omega
    · exact ⟨0,by simp,by simp [load], by simpa [edgeBill,rankBill] using (Nat.le_of_not_gt pay)⟩
  | @split A U L R V W eq dis budget _ _ ih₁ ih₂ =>
    obtain ⟨x,px,sx,bx⟩ := ih₁
    obtain ⟨y,py,sy,by'⟩ := ih₂
    let z : MeshBlock k → ℕ := fun i => x i + y i
    have plus (f : MeshBlock k → ℕ) : (∑ i, z i * f i) = (∑ i, x i * f i) + ∑ i, y i * f i := by
      simp [z,add_mul,sum_add_distrib]
    refine ⟨z,?_,fun j => ?_,?_⟩
    · intro b hp
      change 0 < x b+y b at hp
      rcases Nat.add_pos_iff_pos_or_pos.mp hp with hx|hy
      · exact px b hx
      · exact py b hy
    · rw [load,plus,← eq]
      exact (Nat.add_le_add (sx j) (sy j)).trans (disjoint_slots dis _)
    · rw [edgeBill,rankBill,plus,plus,Nat.mul_add]
      have h := Nat.mul_le_mul_left (2*k) budget
      rw [Nat.mul_add] at h
      have sz := card_union_of_disjoint dis
      rw [eq] at sz
      unfold edgeBill rankBill at bx by'
      omega

theorem rows_of_split (hk : 0 < k) (hq : (cycles G).card ≤ k^2)
    {A : Finset (Fin m)} {U : Finset (Fin n)} (pieces : Decomposition G A U) :
    ∃ z : MeshBlock k → ℕ, (∀ j, load z j ≤ (selected G A (j.val+1)).card) ∧
      2*k*(A.card+1-U.card) + edgeBill z ≤ A.card + 2*k*rankBill z := by
  obtain ⟨z,_,s,b⟩ := rows_of_split_supported (fun _ => True) (fun _ => trivial) hk hq pieces
  exact ⟨z,s,b⟩

theorem unit_rows_supported (P : ∀ {m n : ℕ}, Edges m n → Prop)
    (allow : ∀ {A U} (h : Inside G A U), P (encoded G h)) (hk : 0 < k) (hn : 0 < n) (hq : (cycles G).card ≤ k^2) :
    ∃ z : MeshBlock k → ℕ, (∀ b, 0 < z b → P b.val.2.2) ∧ (∀ j, load z j ≤ cycleCount G (j.val+1)) ∧
      2*k*(m+1-n)+edgeBill z ≤ m+2*k*rankBill z := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  simpa [selected,cycleCount] using rows_of_split_supported P allow hk hq (decompose G univ univ
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) ne)


theorem unit_rows (hk : 0 < k) (hn : 0 < n) (hq : (cycles G).card ≤ k^2) :
    ∃ z : MeshBlock k → ℕ, (∀ j, load z j ≤ cycleCount G (j.val+1)) ∧
      2*k*(m+1-n)+edgeBill z ≤ m+2*k*rankBill z := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  simpa [selected,cycleCount] using rows_of_split hk hq (decompose G univ univ
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) ne)

end
end DistinctCycleLengths.Mesh.BlockSplit
