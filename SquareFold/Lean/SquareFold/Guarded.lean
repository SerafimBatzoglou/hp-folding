module

public import SquareFold.ProtectedTrim

/-! When slot h has a protected boundary, a block incident to h
loses at most one center. For h = 0 include its lift at index n. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP
open Sites (Board)

def toll (n h i j : ℕ) :=
  if i = h ∨ j = h ∨ (h = 0 ∧ j = n) then 0 else 1

structure Guarded (x : ℕ → ℕ) (n top h : ℕ) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j
  one : ∀ i, i ≤ top →
    x (i+(n-top)) ≤ x i + top + 1 + toll n h i (i+(n-top))
  two : ∀ i m l t, 1 ≤ m → m ≤ n-top → 1 ≤ l → i+l ≤ top →
    t = l ∨ t+l = top+1 →
    x (i+m) ≤ x i + t + toll n h i (i+m) ∨
    x (i+(n-top)+l) + t ≤ x (i+m+l-1) + top + 1 + toll n h (i+m+l-1) (i+(n-top)+l)

namespace Arcs
variable {w : Word} {b : Board w} {U V : Finset ℤ}
  {u : ℤ} {n top h : ℕ} {v : ℕ → ℤ}

theorem Indexed.guarded (p : Indexed b U V u n v) (z : Limited b top)
    (size : top < n) (atH : OpenAt U (v h)) (atN : h = 0 → OpenAt U (v n)) :
    Guarded (loadAt U v) n top h := by
  have cut (i j : ℕ) : (span U (v i) (v j)).card ≤
      (core U (v i) (v j)).card + 1 + toll n h i j := by
    unfold toll
    split
    · rename_i hit
      rw [Nat.add_zero]
      apply trim_one p.left
      rcases hit with eq|eq|⟨k,eq⟩
      · exact .inl (eq.symm ▸ atH)
      · exact .inr (eq.symm ▸ atH)
      exact .inr (eq.symm ▸ atN k)
    exact trim p.left _ _
  refine ⟨p.mono,?_,?_⟩
  · intro i h
    have q := p.out (i := i) (j := i+(n-top)) (by omega) (by omega)
    have := p.toFrame.single_core z (p.lo (i := i) (by omega))
      (p.lt (j := i+(n-top)) (by omega) (by omega)) (p.hi (by omega)) (by omega)
    have := p.gap (i := i) (j := i+(n-top)) (by omega) (by omega)
    have := cut i (i+(n-top))
    omega
  intro i m l t hm cap hl hi choice
  let j := i+m
  let k := i+m+l-1
  let r := i+(n-top)+l
  have ij : i < j := by unfold j; omega
  have jk : j ≤ k := by unfold j k; omega
  have kr : k < r := by unfold k r; omega
  have rn : r ≤ n := by unfold r; omega
  have a := p.mid jk (by omega)
  have c := p.out (i := i) (j := r) (by omega) rn
  have d := p.toFrame.two_core z (p.lo (by omega)) (p.lt ij (by omega))
    (p.le jk (by omega)) (p.lt kr rn) (p.hi rn)
    (l := l) (by unfold j k at *; omega) (by unfold r at *; omega) choice
  have := p.gap ij.le (by omega)
  have := p.gap kr.le rn
  have := cut i j
  have := cut k r
  change loadAt U v j ≤ loadAt U v i + t + toll n h i j ∨
    loadAt U v r + t ≤ loadAt U v k + top + 1 + toll n h k r
  omega

end Arcs
end SquareFold.Swing
