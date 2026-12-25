module

public import HP3D.StripPaid

/-! Each section keeps both outward bridge slots clear, apart from its designated endpoints. A join across the boundary touches the sections only at those points. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Bend

def bay (x y z : ℤ) (n : ℕ) := {p : Cell |
  p ∈ side z n ∧ (p ∈ Bend.slot x z → p=pt x 0 z) ∧
    (p ∈ Bend.slot y (z+n-1) → p=pt y 0 (z+n-1))}

def spare (x y z : ℤ) (n : ℕ) := Disjoint (Bend.slot x z) (Bend.slot y (z+n-1))

def joinZone (x y z : ℤ) := Bend.slot x (z-1) ∪ Bend.slot y z

variable {x i j y z : ℤ} {n m : ℕ}

theorem seam_eq (x y z : ℤ) : room x y (z-1) = joinZone x y z := by
  simp [room,joinZone]

theorem spare_long (x y z : ℤ) (h : 2 ≤ n) : spare x y z n := by
  apply Set.disjoint_left.mpr
  rintro u ⟨a,_⟩ ⟨b,_⟩
  omega

theorem spare_one (z : ℤ) (a : 2 ≤ x ∧ x ≤ 3) :
    spare 0 x z 1 ∧ spare x 0 z 1 := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro v h g <;>
    simp [Bend.slot,endX,show x ≠ 0 by omega] at h g <;> omega

theorem boundaryL (x i j z : ℤ) (n : ℕ) (p : Cell)
    (b : p ∈ bay x i z n) (a : p ∈ joinZone i j (z+n)) :
    p=pt i 0 (z+n-1) := by
  rcases a with a|a
  · exact b.2.2 a
  have := b.1.2.2.2.2
  have := a.1
  omega

theorem boundaryR (x i j y z : ℤ) (n m : ℕ) (p : Cell)
    (a : p ∈ bay x i z n ∪ joinZone i j (z+n)) (b : p ∈ bay j y (z+n) m) :
    p=pt j 0 (z+n) := by
  have := b.1.2.2.2.1
  rcases a with a|a|a
  · have := a.1.2.2.2.2
    omega
  · have := a.1
    omega
  exact b.2.1 a

theorem in_side (h : allowed i j) (a : 0 < n) (b : 0 < m) :
    joinZone i j (z+n) ⊆ side z (n+m) := by
  intro v e
  unfold allowed at h
  simp only [joinZone,Bend.slot,Set.mem_union,Set.mem_ofPred_eq,endX] at e
  simp only [side,Set.mem_ofPred_eq]
  split_ifs at e <;> omega

theorem combined (h : allowed i j) (a : 0 < n) (b : 0 < m)
    (l : spare x i z n) (r : spare j y (z+n) m) :
    (bay x i z n ∪ joinZone i j (z+n)) ∪ bay j y (z+n) m ⊆ bay x y z (n+m) := by
  have f : z+((n+m:ℕ):ℤ)-1=z+n+m-1 := by omega
  intro v e
  refine ⟨?_,?_,?_⟩
  · rcases e with (u|u)|u
    · have := u.1
      simp only [side,Set.mem_ofPred_eq] at this ⊢
      omega
    · exact in_side h a b u
    have := u.1
    simp only [side,Set.mem_ofPred_eq] at this ⊢
    omega
  · intro t
    have := t.1
    rcases e with (u|(u|u))|u
    · exact u.2.1 t
    · exact (Set.disjoint_left.mp l t u).elim
    · have := u.1; omega
    have := u.1.2.2.2.1; omega
  rw [f]
  intro t
  have := t.1
  rcases e with (u|(u|u))|u
  · have := u.1.2.2.2.2; omega
  · have := u.1; omega
  · exact (Set.disjoint_left.mp r u t).elim
  exact u.2.2 t

end HP3D.Profile.Runs.Strip
