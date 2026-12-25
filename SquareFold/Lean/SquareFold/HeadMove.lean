module

public import SquareFold.HeadRoom

/-! Moving the representative of an inserted partner back by
one step, or of a double back by two, preserves strict order. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

def Spot (C T : Finset ℤ) (Z : List Token) (a : Token) (t : ℤ) : Prop :=
  match a with
  | .inl x => x ∈ C ∧ (t = x ∨ (t = x-1 ∧ Sum.inr t ∉ Z))
  | .inr y => y ∈ tips T ∧ t = first T y

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y : ℤ}

theorem Sides.opposite (s : Sides A B) (a : x ∈ X rev (centers A)) (b : y ∈ X rev B) :
    (x-y)%2 = 1 := by
  rw [sub_eq_add_neg]
  exact (s.distance a (signed_flip b)).2.2

theorem Sides.partners (s : Sides A B) (a : x ∈ X rev B) (b : y ∈ X rev B) :
    (x-y)%2 = 0 := by
  obtain ⟨_,_,g⟩ := s
  obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨j,r,rfl⟩ := Finset.mem_image.mp b
  have e := (mem_side.mp (g l)).2.trans (mem_side.mp (g r)).2.symm
  have eq : i.val % 2 = j.val % 2 := by
    by_cases u : i.val % 2 = 0 <;> by_cases v : j.val % 2 = 0 <;>
      simp [evenIdx,u,v] at e <;> omega
  cases rev <;> simp [coord] <;> omega

theorem first_bounds (T : Finset ℤ) (y : ℤ) : y-2 ≤ first T y ∧ first T y ≤ y := by
  unfold first
  split <;> omega

theorem spot_lt {Z : List Token} {a b : Token} (s : Sides A B) (d : Disjoint A B)
    (h : (inventory A B rev).IsChain (room Z)) (i : a ∈ Z) (j : b ∈ Z)
    (p : Spot (X rev (centers A)) (X rev B) Z a x)
    (q : Spot (X rev (centers A)) (X rev B) Z b y)
    (e : site a < site b) : x < y := by
  cases a with
  | inl u =>
    obtain ⟨l,r⟩ := p
    cases b with
    | inl v =>
      obtain ⟨m,g⟩ := q
      have := s.spaced rev _ l _ m e
      omega
    | inr v =>
      obtain ⟨m,g⟩ := q
      have w := room_step (disjoint d rev) h l m i j
      have f := s.opposite l (Finset.mem_sdiff.mp m).1
      have := first_bounds (X rev B) v
      change u < v at e
      omega
  | inr u =>
    obtain ⟨l,r⟩ := p
    have c := first_bounds (X rev B) u
    cases b with
    | inl v =>
      obtain ⟨_,g⟩ := q
      change u < v at e
      rcases g with g|⟨f,ne⟩
      · omega
      have t : y ≠ u := fun m => ne (m.symm ▸ i)
      omega
    | inr v =>
      obtain ⟨m,g⟩ := q
      have w := s.partners (Finset.mem_sdiff.mp l).1 (Finset.mem_sdiff.mp m).1
      change u < v at e
      by_cases t : v-2 = u
      · have b : single (X rev B) v = true := decide_eq_true (t.symm ▸ (Finset.mem_sdiff.mp l).2)
        rw [first,b,ite_eq_left rfl] at g
        omega
      have := first_bounds (X rev B) v
      omega

end SquareFold.Alignment
