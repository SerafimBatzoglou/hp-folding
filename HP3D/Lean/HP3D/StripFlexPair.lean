module

public import HP3D.StripFlexWord

/-! An executable check of an ordinary row skipping one internal H, with the premium read from its own arc. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

open Burst.Lane

/-- A numerical move describes an entire consumed suffix except for
the current flag x. -/
def Takes (h : Tape) (x : Bool) (s t : Burst.Shape) (n : ℕ) (D : ℤ) :=
  ∃ u, (∃ b, h.flags=b++u) ∧ u.length=n ∧ Move s.i t.i u x D

def matchPair (f : ℕ → Index) (h : Tape) (a k n i : ℕ) :=
  decide (a<113 ∧ k<(f a).size ∧ n+1≤h.n ∧ i<n ∧
    (f a).slot k%8192=packedPair h.v i (n-1-i))

def netPair (f : ℕ → Index) (h : Tape) (a k n i : ℕ) : ℤ :=
  let j := n-1-i
  (bid (arcAt ((f a).slot k/8192) i) [left h.v j,right h.v j] : ℤ)-1

variable {t : Bool → List Burst.Shape} {f : ℕ → Index} {h : Tape}
  {a k n i : ℕ} {s : Burst.Shape} {p : Bool}

theorem takesPair (g : Burst.Book t) (r : Index.Accurate t f)
    (m : (t p)[a]?=some s) (b : s.base≤384) (l : n=s.n)
    (c : matchPair f h a k n i) (x : Bool) :
    Takes h x s s (n+1) (netPair f h a k n i) := by
  simp only [matchPair,decide_eq_true_eq] at c
  obtain ⟨y,z⟩ := Index.access r c.1 m c.2.1
  let j := n-1-i
  have e : n+1=i+2+j := by unfold j;omega
  have q : (front h.v i j).length=i := size_word ..
  rw [c.2.2.2.2,← pairCode] at z
  change code (front h.v i j ++ true :: Lane.word j h.v) ∈ _ at z
  have w := splitPair (g.row m) b y z (by
    rw [List.length_append,List.length_cons,q,size_word]
    omega) (left h.v j) (right h.v j) x
  rw [q] at w
  refine ⟨Lane.word (n+1) h.v,past c.2.2.1,size_word ..,?_⟩
  rw [e,separate]
  exact w

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
