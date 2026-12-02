module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Image

/-! A shortest path is induced; its vertex set determines its two ends. -/

@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

structure InducedPath (G : SimpleGraph V) (a b : V) where
  length : ℕ
  vertex : Fin (length+1) → V
  injective : Function.Injective vertex
  first : vertex 0 = a
  last : vertex (Fin.last _) = b
  adj : ∀ i j, G.Adj (vertex i) (vertex j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val

theorem exists_induced_path {a b : V} (h : G.Reachable a b) : Nonempty (InducedPath G a b) := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  let w (i : Fin (p.length+1)) := p.getVert i.val
  have dist (i : Fin (p.length+1)) : G.dist a (w i) = i.val := by
    have hd := (length_eq_dist_of_subwalk hp (p.isSubwalk_take i.val)).symm
    simpa [w,p.take_length, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)] using hd
  have close (i j : Fin (p.length+1)) (e : G.Adj (w i) (w j)) : j.val ≤ i.val+1 := by
    rw [← dist]
    have walk := dist_le ((p.take i.val).append e.toWalk)
    simpa [w,Walk.take_length,Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)] using walk
  have inj : Function.Injective w := by
    intro i j eq
    apply Fin.ext
    rw [← dist, ← dist,eq]
  refine ⟨⟨p.length,w,inj,by simp [w],by simp [w],?_⟩⟩
  intro i j
  constructor
  · intro edge
    have d1 := close i j edge
    have d2 := close j i edge.symm
    have dn : i.val ≠ j.val := fun eq => edge.ne (congrArg w (Fin.ext eq))
    omega
  · rintro (eq|eq)
    · have hi := p.adj_getVert_succ (i := i.val) (by omega : i.val < p.length)
      simpa [w,eq] using hi
    · have hj := p.adj_getVert_succ (i := j.val) (by omega : j.val < p.length)
      simpa [w,eq] using hj.symm

def pathSet [DecidableEq V] {a b : V} (p : InducedPath G a b) := Finset.univ.image p.vertex

def IsEnd (G : SimpleGraph V) (s : Finset V) (v : V) : Prop :=
  v ∈ s ∧ ∀ i ∈ s, ∀ j ∈ s, G.Adj v i → G.Adj v j → i = j

theorem path_ends [DecidableEq V] {a b : V} (p : InducedPath G a b) (v : V) :
    IsEnd G (pathSet p) v ↔ v = a ∨ v = b := by
  constructor
  · rintro ⟨hv,one⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    by_cases first : i.val = 0
    · exact Or.inl ((congrArg p.vertex (Fin.ext first)).trans p.first)
    by_cases last : i.val = p.length
    · exact Or.inr ((congrArg p.vertex (Fin.ext last)).trans p.last)
    let u : Fin (p.length+1) := ⟨i.val-1,by omega⟩
    let w : Fin (p.length+1) := ⟨i.val+1,by omega⟩
    have uadj := (p.adj i u).mpr (Or.inr (by dsimp [u]; omega))
    have wadj := (p.adj i w).mpr (Or.inl rfl)
    have ne := congrArg Fin.val (p.injective (one
      _ (mem_image_of_mem _ (mem_univ u)) _ (mem_image_of_mem _ (mem_univ w)) uadj wadj))
    dsimp [u,w] at ne; omega
  · rintro (rfl|rfl)
    · apply (congrArg (IsEnd G (pathSet p)) p.first).mp
      refine ⟨mem_image_of_mem _ (mem_univ 0),?_⟩
      rintro _ hi _ hj h₁ h₂
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      have h1 := (p.adj 0 i).mp h₁
      have h2 := (p.adj 0 j).mp h₂
      apply congrArg p.vertex; apply Fin.ext; simp at h1 h2; omega
    · apply (congrArg (IsEnd G (pathSet p)) p.last).mp
      refine ⟨mem_image_of_mem _ (mem_univ (Fin.last _)),?_⟩
      rintro _ hi _ hj h₁ h₂
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      have h1 := (p.adj (Fin.last _) i).mp h₁
      have h2 := (p.adj (Fin.last _) j).mp h₂
      apply congrArg p.vertex; apply Fin.ext; simp at h1 h2; omega

end
end DistinctCycleLengths.Mesh.EarCount
