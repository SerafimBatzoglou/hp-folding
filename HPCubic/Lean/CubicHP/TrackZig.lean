module

public import CubicHP.TrackArc

/-! Extend a vertical edge by a staircase in two adjacent layers.
The diagonal sum stays in two consecutive levels. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def stair (x y z : ℤ) (j : ℕ) : Site :=
  (x-(↑(j/2 : ℕ) : ℤ),y+(↑((j+1)/2 : ℕ) : ℤ),z)

def zig (x y z w : ℤ) (a b i : ℕ) : Site :=
  if i ≤ (a+b)/2 then stair x y z (i-a) else stair x y w (b-i)

def Steps (x y z w : ℤ) (p : Site) :=
  X p ≤ x ∧ y ≤ Y p ∧ x+y ≤ X p+Y p ∧ X p+Y p ≤ x+y+1 ∧ (Z p = z ∨ Z p = w)

theorem stair_step (x y z : ℤ) (j : ℕ) :
    Adj (stair x y z j) (stair x y z (j+1)) := by
  simp [stair,Adj,dirs,Prod.mk_sub_mk]
  omega

theorem zig_arc (x y z w : ℤ) {a b : ℕ} (l : a < b) (h : (b-a)%2 = 1)
    (u : z+1 = w ∨ w+1 = z) :
    Arc (zig x y z w a b) a b (x,y,z) (x,y,w) (Steps x y z w) := by
  refine ⟨⟨l.le,?_,?_,?_⟩,?_,?_⟩
  · intro i v r
    unfold zig
    split <;> simp [Steps,stair,X,Y,Z] <;> omega
  · intro i v r
    unfold zig
    split_ifs
    · rw [show i+1-a = i-a+1 by omega]
      exact stair_step _ _ _ _
    · rw [show b-(i+1) = i-a by omega]
      simp [stair,Adj,dirs,Prod.mk_sub_mk]
      omega
    · omega
    apply adj_symm
    rw [show b-i = (b-(i+1))+1 by omega]
    exact stair_step _ _ _ _
  · intro i v r j p q
    unfold zig
    split_ifs <;> simp only [stair,Prod.mk.injEq] <;> omega
  · simp [zig,stair,show a ≤ (a+b)/2 by omega]
  simp [zig,stair,show ¬b ≤ (a+b)/2 by omega]

end CubicHP.Ratio.Slide.Board
