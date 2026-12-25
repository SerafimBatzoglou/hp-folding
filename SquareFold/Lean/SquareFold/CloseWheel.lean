module

public import SquareFold.CloseRotate

/-! The two-interval inequalities starting at arbitrary ranks. The
last endpoint of an open count may be the lifted first midpoint. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)

structure Wheel (X Y : ℕ → ℕ) (n a top : ℕ) : Prop where
  period : ∀ i, i < n → X (i+n) = X i + a ∧ Y (i+n) = Y i + a
  adjacent : ∀ i, i < n → X i ≤ Y i ∧ Y i ≤ X i+1 ∧ Y i ≤ X (i+1)
  one : ∀ i, i < n → X (i+(n-top)) ≤ X i + top + 1 ∧ Y (i+(n-top)) ≤ Y i + top + 1
  two : ∀ i m l t, i < n → 1 ≤ m → m ≤ n-top → 1 ≤ l → l < top →
    t = l ∨ t+l = top+1 →
    (Y (i+m) ≤ X i + t + 1 ∨ X (i+((n-top)+l)) + t ≤ Y (i+(m+l-1)) + top) ∧
    (X (i+m) < Y i + t ∨ Y (i+((n-top)+l)) + t ≤ X (i+(m+l-1)) + top + 2)

structure Peak (X Y : ℕ → ℕ) (n top h t : ℕ) : Prop where
  first : Y h + t ≤ X (h+1)
  mixed : ∀ l k, 1 ≤ l → l ≤ top → k = l ∨ k+l = top+1 →
    k ≤ t → X (h+(l+(n-top))) + k ≤ Y (h+l) + top

theorem Peak.reduce {X Y : ℕ → ℕ} {n top h t r : ℕ}
    (p : Peak X Y n top h t) (hr : r ≤ t) : Peak X Y n top h r :=
  ⟨by have := p.first; omega,fun l k a b c d => p.mixed l k a b c (d.trans hr)⟩

namespace Indexed
variable {w : Word} {b : Board w} {U V A : Finset ℤ} {n h i top : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

local notation "X" => lap n U.card (loadAt U v)
local notation "Y" => lap n U.card (afterAt U v)

variable (p : Indexed b U V u n v)
include p

theorem turn_x (hh : h < n) (hi : i ≤ n) :
    loadAt (turn b U (v h)) (pivot b v n h) i + loadAt U v h = X (h+i) := by
  have a := p.turn_count p.left p.sites hh
    (d := 0) le_rfl (by decide) (i := i) (by omega)
  simp only [add_zero] at a
  exact a

theorem turn_y (hh : h < n) (hi : i < n) :
    afterAt (turn b U (v h)) (pivot b v n h) i + loadAt U v h = Y (h+i) :=
  p.turn_count p.left p.sites hh (d := 1) (by decide) le_rfl (.inl hi)

theorem wheel (z : Low b top) (pos : 0 < top) (many : top+1 < n) :
    Wheel X Y n U.card top := by
  have base (h : ℕ) (hh : h < n) := (p.pivoted hh).close_windows z (by omega : top < n)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    simp [lap,hi]
  · intro i hi
    have c := base i hi
    have := c.interleave 0 (by omega)
    have := c.next 0 (by omega)
    have := p.turn_x hi (i := 0) (by omega)
    have := p.turn_x hi (i := 1) (by omega)
    have := p.turn_y hi (i := 0) (by omega)
    simp only [add_zero,zero_add] at *
    omega
  · intro i hi
    have := (base i hi).one 0 (by omega)
    have := p.turn_x hi (i := 0) (by omega)
    have := p.turn_y hi (i := 0) (by omega)
    have := p.turn_x hi (i := n-top) (by omega)
    have := p.turn_y hi (i := n-top) (by omega)
    simp only [add_zero,zero_add] at *
    omega
  intro i m l t hi hm cap hl hlt choice
  have := (base i hi).two 0 m l t hm cap hl (by omega) choice
  have := p.turn_x hi (i := 0) (by omega)
  have := p.turn_y hi (i := 0) (by omega)
  have := p.turn_x hi (i := m) (by omega)
  have := p.turn_y hi (i := m) (by omega)
  have := p.turn_x hi (i := n-top+l) (by omega)
  have := p.turn_y hi (i := n-top+l) (by omega)
  have := p.turn_x hi (i := m+l-1) (by omega)
  have := p.turn_y hi (i := m+l-1) (by omega)
  simp only [add_zero,zero_add] at *
  omega

theorem peak (z : Low b top) (pos : 0 < top) (many : top+1 < n)
    (hh : h < n) (sub : A ⊆ U) (clear : Clear b.n A V)
    (slot : ∀ x ∈ A, v h < x ∧ x < v (h+1)) : Peak X Y n top h A.card := by
  have inside : ∀ x ∈ turn b A (v h), pivot b v n h 0 < x ∧ x < pivot b v n h 1 := by
    intro x m
    obtain ⟨y,i,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨left,right⟩ := slot y i
    simp only [roll,left.not_gt,ite_false,pivot,add_zero,hh,ite_true]
    refine ⟨left,?_⟩
    split
    · exact right
    rw [show h+1-n = 0 by omega,p.start,← p.last,← show h+1 = n by omega]
    exact right
  have c := (p.pivoted hh).close_first z pos many (Finset.image_mono _ sub) inside
    (clear.roll_at (b := b) _)
  have size : (turn b A (v h)).card = A.card := p.left.roll_card b.pos sub _
  unfold turn at size
  rw [size] at c
  constructor
  · have := c.first
    have := p.turn_x hh (i := 1) (by omega)
    have := p.turn_y hh (i := 0) (by omega)
    simp only [add_zero] at *
    omega
  intro l k hl hi choice cap
  have := c.mixed l k hl hi choice cap
  have := p.turn_x hh (i := l+(n-top)) (by omega)
  have := p.turn_y hh (i := l) (by omega)
  omega

end Indexed
end SquareFold.Swing.Arcs
